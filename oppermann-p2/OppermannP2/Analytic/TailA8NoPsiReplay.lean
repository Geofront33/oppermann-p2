module

public import OppermannP2.Analytic.TailA8NoPsiNumbers
public import LegendreP2.ProofNumeral
public import LegendreP2.ScoredModel.Block56
public import LegendreP2.ScoredModel.Seed
public meta import OppermannP2.Analytic.TailA8NoPsiNumbers
public meta import LegendreP2.ProofNumeral

@[expose] public section

/-! Packed replay for the A8 table priced by the integrated Chebyshev bound. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open LegendreP2 Rosser.Groups Rosser.Groups.VectorWords Rosser.Groups.ModelBank Lean Elab Command Meta

set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

private meta def natural (expr : Expr) : Term.TermElabM ℕ := do
  if let some n ← ProofNumeral.decode? expr then return n
  throwError "expected a packed checkpoint numeral"

private def wordsExpr (w : Words) : Expr :=
  mkApp2 (mkConst ``Words.mk)
    (ProofNumeral.encodeWith w.lower 4096 ProofNumeral.fingerprintedLeaf)
    (ProofNumeral.encodeWith w.upper 4096 ProofNumeral.fingerprintedLeaf)

private theorem advance_from {a v n : ℕ} {seed w t : Words}
    (before : run a=some seed → run v=some w)
    (block : segment spec 0 v w n=some t) : run a=some seed → run (v+n)=some t :=
  fun h => advance (before h) block

private partial def pack (data : ByteArray) (offset width : ℕ) : ℕ := Id.run do
  if width=0 then return 0
  if width=1 then
    let mut result := 0
    for i in [:8] do result := result ||| (data[8*offset+i]!.toNat <<< (8*i))
    return result
  let split := width/2
  return (pack data offset split <<< (160*(width-split))) |||
    pack data (offset+split) (width-split)

private def checkpointFromFile (fileName : String) : Term.TermElabM Words := do
  let data ← IO.FS.readBinFile (System.FilePath.mk fileName)
  let levels := ScoredSieve.Model.levels
  unless data.size == 16*levels do throwError "invalid A8 checkpoint size in {fileName}"
  return ⟨pack data 0 levels, pack data levels levels⟩

/-- Introduce the numeric input of an independent block as a proof
hypothesis. The preceding checked block later supplies precisely this word. -/
elab "a8NoPsiEntry " a:num " from " file:str : command => liftTermElabM do
  let a := a.getNat
  let word := wordsExpr (← checkpointFromFile file.getString)
  let eq ← mkEq (mkApp (mkConst ``run) (mkRawNatLit a))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) word)
  let value ← withLocalDeclD `h eq (fun h => mkLambdaFVars #[h] h)
  let name := Name.str (←getCurrNamespace) s!"at{a}"
  addDecl (.thmDecl {name, type := ←mkArrow eq eq, value, levelParams := []})

/-- Extend a certified checkpoint with an exact kernel-checked segment. -/
private meta def checkedReplay (a b : ℕ) (file : Option String) : Term.TermElabM Unit := do
  unless a < b do throwError "expected an increasing score segment"
  let current ← getCurrNamespace
  let previous := Name.str current s!"at{a}"
  let info ← getConstInfo previous
  let conditional := info.type.isForall
  let priorType := if conditional then info.type.bindingBody! else info.type
  let some (_, _, rhs) := priorType.eq? | throwError "expected a checkpoint equality"
  let old := rhs.appArg!
  let output ← match file with
    | some checkpoint => pure (wordsExpr (← checkpointFromFile checkpoint))
    | none =>
      let before : Words := ⟨← natural old.getAppArgs[0]!, ← natural old.getAppArgs[1]!⟩
      let some after := segment spec 0 a before (b-a) | throwError "invalid transition {a} to {b}"
      pure (wordsExpr after)
  let endpoint := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) output
  let fields := #[mkRawNatLit a, mkRawNatLit (b-a), old, output, mkConst previous, ← mkEqRefl endpoint]
  let type ← mkEq (mkApp (mkConst ``run) (mkRawNatLit b)) endpoint
  let name := Name.str current s!"at{b}"
  if conditional then
    let entry := info.type.bindingDomain!
    let some (_, left, right) := entry.eq? | throwError "expected an entry checkpoint"
    let fields := #[left.appArg!, fields[0]!, fields[1]!, right.appArg!] ++ fields.extract 2 fields.size
    let value := mkAppN (mkConst ``advance_from) fields
    addDecl (.thmDecl {name, levelParams := [], type := ←mkArrow entry type, value})
  else
    let value := mkAppN (mkConst ``advance) fields
    addDecl (.thmDecl {name, levelParams := [], type, value})

elab "replayA8NoPsi " a:num " through " b:num : command =>
  liftTermElabM (checkedReplay a.getNat b.getNat none)

elab "replayA8NoPsiSnapshot " a:num " through " b:num " from " file:str : command =>
  liftTermElabM (checkedReplay a.getNat b.getNat (some file.getString))

private theorem from_original {v : ℕ} {w : Words} (h : v≤100) (old : ScoredSieve.Model.run v=some w) :
    run v=some w :=
  (run_eq_original h).trans old

elab "a8NoPsiSeed88" : command => liftTermElabM do
  let old := mkConst ``ScoredSieve.Model.Block56.at88
  let entry := mkConst ``ScoredSieve.Model.at56
  let output ← inferType (mkApp old entry)
  let some (_, _, rhs) := output.eq? | throwError "expected an original checkpoint equality"
  let type ← mkEq (mkApp (mkConst ``run) (mkRawNatLit 88)) rhs
  let cutoff ← Term.elabTerm (← `(show (88:ℕ)≤100 from by decide)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let cutoff ← instantiateMVars cutoff
  let value := mkAppN (mkConst ``from_original)
    #[mkRawNatLit 88, rhs.appArg!, cutoff, mkApp old entry]
  let name := Name.str (←getCurrNamespace) "at88"
  addDecl (.thmDecl {name, levelParams := [], type, value})

a8NoPsiSeed88

end OppermannP2.TailA8Repriced.NoFinitePsi
