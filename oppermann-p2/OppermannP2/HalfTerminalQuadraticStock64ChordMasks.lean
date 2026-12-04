import OppermannP2.HalfTerminalQuadraticStock64ChordWindow
import OppermannP2.HalfTerminalQuadraticStock64Middle

/-! Translating by a stage's first score leaves only two address patterns. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term LegendreP2.FiniteSieve.SimdWords

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option exponentiation.threshold 45000

private def origin : ℕ := 2245

def addressPanel (relative : ℕ) : ℕ := (relative-origin)/192

private structure RelativeMask where
  first : ℕ
  count : ℕ
  bits : ℕ
  deriving Inhabited

elab "stock64RelativeMasks%" : term => do
  let some root := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing the score-cover source directory"
  let path := root / "../data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/cover99-square192.tsv"
  let rows ← IO.FS.lines path
  let mut shapes := #[]
  for lanes in [4,8] do
    let mut addresses := Array.replicate 10 (#[] : Array Nat)
    for line in rows do
      let some lower := (line.splitOn "\t").head?.bind String.toNat?
        | throwError "invalid lower score in {line}"
      for offset in [:lanes] do
        let relative := 33537-lower+offset
        let panel := (relative-2245)/192
        if panel≥addresses.size then throwError "invalid panel for {line}"
        addresses := addresses.modify panel (·.push relative)
    let mut shape := #[]
    for panel in addresses do
      let some seed := panel[0]? | throwError "empty address panel"
      let first := panel.foldl min seed
      let last := panel.foldl max seed
      let laneBits := LegendreP2.FiniteSieve.SimdWords.width
      let bits := panel.foldl (fun acc x => acc ||| ((radix-1) <<< (laneBits*(x-first)))) 0
      shape := shape.push (mkApp3 (mkConst ``RelativeMask.mk)
        (mkRawNatLit first) (mkRawNatLit (last-first+1)) (mkRawNatLit bits))
    shapes := shapes.push (← Meta.mkArrayLit (mkConst ``RelativeMask) shape.toList)
  Meta.mkArrayLit (mkApp (mkConst ``Array [.zero]) (mkConst ``RelativeMask)) shapes.toList

private def relativeMasks : Array (Array RelativeMask) := stock64RelativeMasks%

private def offsetMask (wide : Bool) (panel : ℕ) : RelativeMask :=
  ((relativeMasks[if wide then 1 else 0]?).getD #[])[panel]!

def middleWindow (stage panel : ℕ) : ChordWindow :=
  let w := offsetMask (decide (2112 ≤ stage)) panel
  ⟨firstScore stage+w.first,w.count,w.bits⟩

private def queryCovered (wide : Bool) (i : Fin 99) (offset : ℕ) : Prop :=
  let relative := 33537-(rowAt i).lo+offset
  let w := offsetMask wide (addressPanel relative)
  w.first ≤ relative ∧ relative < w.first+w.count ∧ digit w.bits (relative-w.first)=radix-1

private instance (wide : Bool) (i : Fin 99) (o : ℕ) : Decidable (queryCovered wide i o) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _ ∧ _ = _))

private theorem checkedNarrow : ∀ (i : Fin 99) (o : Fin 4), queryCovered false i o := by
  decide +kernel

private theorem checkedWide : ∀ (i : Fin 99) (o : Fin 8), queryCovered true i o := by
  decide +kernel

theorem middleWindow_contains (i : Fin 99) {k : ℕ} (first : 5633 ≤ k) (last : k < 8705) :
    let j := middleStage k
    let q := 33537-(rowAt i).lo+k
    let w := middleWindow j (addressPanel (q-firstScore j))
    w.first≤q ∧ q<w.first+w.count ∧ digit w.mask (q-w.first)=radix-1 := by
  dsimp only
  obtain ⟨_, _, begins, ends⟩ := middle_stage_range first last
  let j := middleStage k
  let q := 33537-(rowAt i).lo+k
  have location : q-firstScore j=33537-(rowAt i).lo+(k-firstScore j) := by dsimp [q, j]; omega
  change firstScore j ≤ k at begins
  change k < firstScore j+scoreCount j at ends
  have offset : k-firstScore j < scoreCount j := by omega
  suffices found : queryCovered (decide (2112≤j)) i (k-firstScore j) by
    have base : firstScore j ≤ q := by dsimp only [q]; omega
    change let w := middleWindow j (addressPanel (q-firstScore j));
      w.first≤q ∧ q<w.first+w.count ∧ digit w.mask (q-w.first)=radix-1
    unfold queryCovered at found
    rw [← location] at found
    unfold middleWindow
    dsimp only at found ⊢
    obtain ⟨lower, upper, selected⟩ := found
    exact ⟨by omega, by omega, by rwa [show
      q-(firstScore j+(offsetMask (decide (2112≤j)) (addressPanel (q-firstScore j))).first) =
      q-firstScore j-(offsetMask (decide (2112≤j)) (addressPanel (q-firstScore j))).first by omega]⟩
  unfold scoreCount at offset
  by_cases stage : j < 2112
  · simp only [ite_eq_left stage] at offset
    simpa only [decide_eq_false (by omega : ¬2112≤j)] using checkedNarrow i ⟨_,offset⟩
  · simp only [ite_eq_right stage] at offset
    simpa only [decide_eq_true (by omega : 2112≤j)] using checkedWide i ⟨_,offset⟩

theorem middle_panel_lt (i : Fin 99) {k : ℕ} (first : 5633 ≤ k) (last : k < 8705) :
    addressPanel (33537-(rowAt i).lo+k-firstScore (middleStage k)) < 10 := by
  obtain ⟨_, _, begins, ends⟩ := middle_stage_range first last
  have rowLower := (rowAt_bounds i).1
  have groupWidth : scoreCount (middleStage k) ≤ 8 := by unfold scoreCount; split_ifs <;> decide
  unfold addressPanel origin
  omega

#print axioms middleWindow_contains

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
