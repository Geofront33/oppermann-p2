module

public import OppermannP2.Analytic.TailA8RepricedNumbers
public import LegendreP2.ScoredSieveReplay
public import LegendreP2.ProofNumeral
public meta import OppermannP2.Analytic.TailA8RepricedNumbers
public meta import LegendreP2.ScoredSieveReplay
public meta import LegendreP2.ProofNumeral

@[expose] public section

/-! Packed integer replay for the repriced A8 table. -/

namespace OppermannP2.TailA8Repriced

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

/-- Introduce the numeric input of an independent block as a proof
hypothesis. The preceding checked block later supplies precisely this word. -/
elab "repricedEntry " a:num " from " file:str : command => liftTermElabM do
  let a := a.getNat
  let data ← IO.FS.readBinFile (System.FilePath.mk file.getString)
  let levels := ScoredSieve.Model.levels
  unless data.size==16*levels do throwError "invalid repriced checkpoint {a}"
  let word := wordsExpr ⟨pack data 0 levels, pack data levels levels⟩
  let eq ← mkEq (mkApp (mkConst ``run) (mkRawNatLit a))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) word)
  let value ← withLocalDeclD `h eq (fun h => mkLambdaFVars #[h] h)
  let name := Name.str (←getCurrNamespace) s!"at{a}"
  addDecl (.thmDecl {name, type := ←mkArrow eq eq, value, levelParams := []})

/-- Extend a certified checkpoint with an exact kernel-checked segment. -/
elab "replayRepriced " a:num " through " b:num : command => liftTermElabM do
  let a := a.getNat
  let b := b.getNat
  unless a < b do throwError "expected an increasing score segment"
  let current ← getCurrNamespace
  let previous := Name.str current s!"at{a}"
  let info ← getConstInfo previous
  let conditional := info.type.isForall
  let priorType := if conditional then info.type.bindingBody! else info.type
  let some (_, _, rhs) := priorType.eq? | throwError "expected a checkpoint equality"
  let old := rhs.appArg!
  let before : Words := ⟨← natural old.getAppArgs[0]!, ← natural old.getAppArgs[1]!⟩
  let some after := segment spec 0 a before (b-a) | throwError "invalid transition {a} to {b}"
  let output := wordsExpr after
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

end OppermannP2.TailA8Repriced
