module

public import OppermannP2.Analytic.TailA8RepricedReplay
public import LegendreP2.ScoredSieveSlabReplay
public meta import LegendreP2.ScoredSieveSlabReplay
public meta import LegendreP2.ProofNumeral

@[expose] public section

/-! Exact directed tests for the repriced A10 numerical slabs. -/

namespace OppermannP2.TailA8Repriced

open LegendreP2 ScoredSieve.Model ScoredSieve.Design Rosser.Groups Rosser.Groups.VectorWords
open Lean Elab Command Meta

def repricedTotalsOK (lo hi minus bounds target : ℕ) (w : Words) : Bool :=
  decide (hi≤8192 ∧ minus≤Q ∧ net minus (boundAt bounds)=target ∧ 605*Q<100000*target) &&
    maxOK w.lower ((lo-1)*Gnum/U) (hi*Gnum/U) minus

def Certified (lo hi : ℕ) : Prop :=
  ∃ (w : Words) (minus bounds target : ℕ), run hi = some w ∧
    repricedTotalsOK lo hi minus bounds target w = true ∧
    (List.range 1024).all (markOK lo hi w.upper bounds) = true

private theorem certify (lo hi minus bounds target : ℕ) (w : Words)
    (done_ : run hi=some w) (total : repricedTotalsOK lo hi minus bounds target w=true)
    (marks : (List.range 1024).all (markOK lo hi w.upper bounds)=true) : Certified lo hi :=
  ⟨w, minus, bounds, target, done_, total, marks⟩

private theorem certify_from (entry lo hi minus bounds target : ℕ) (seed w : Words)
    (done_ : run entry=some seed → run hi=some w)
    (total : repricedTotalsOK lo hi minus bounds target w=true)
    (marks : (List.range 1024).all (markOK lo hi w.upper bounds)=true) :
    run entry=some seed → Certified lo hi :=
  fun h => certify lo hi minus bounds target w (done_ h) total marks

/-- The external binary file proposes directed maxima. Every maximum and
the final integer inequality are checked against the kernel-replayed word. -/
elab "verifyRepricedSlab " label:ident row:num "," lo:num "," hi:num "," net:num
    " from " table:str : command => liftTermElabM do
  let row := row.getNat
  let lo := lo.getNat
  let hi := hi.getNat
  let data ← IO.FS.readBinFile (System.FilePath.mk table.getString)
  unless data.size==241*1025*8 && row<241 do throwError "incorrect number of repriced witnesses"
  let (minus, bounds) := readSlabBounds data row 1
  let current ← getCurrNamespace
  let saved := Name.str current s!"at{hi}"
  let info ← getConstInfo saved
  let conditional := info.type.isForall
  let priorType := if conditional then info.type.bindingBody! else info.type
  let some (_, _, w) := priorType.eq? | throwError "expected the certified exit state"
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let fields := #[mkRawNatLit lo, mkRawNatLit hi, mkRawNatLit minus, ProofNumeral.encode bounds 4096,
    mkRawNatLit net.getNat, w.appArg!, mkConst saved, yes, yes]
  let type := mkApp2 (mkConst ``Certified) (mkRawNatLit lo) (mkRawNatLit hi)
  let name := current ++ label.getId
  if conditional then
    let entry := info.type.bindingDomain!
    let some (_, left, right) := entry.eq? | throwError "expected an entry word"
    let fields := #[left.appArg!] ++ fields.extract 0 5 ++ #[right.appArg!] ++ fields.extract 5 fields.size
    let value := mkAppN (mkConst ``certify_from) fields
    addDecl (.thmDecl {name, levelParams := [], type := ←mkArrow entry type, value})
  else
    let value := mkAppN (mkConst ``certify) fields
    addDecl (.thmDecl {name, levelParams := [], type, value})

end OppermannP2.TailA8Repriced
