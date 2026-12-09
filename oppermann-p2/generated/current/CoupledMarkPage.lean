import CoupledLatticeGeometry

/-! Expand a compact marked column over a contiguous page of actual addresses. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve
open SimdWords Simd.Cache
open LegendreP2.Joint.Packed (view)
open CoupledSingleton (round32)

private theorem digit_shift (count word i : ℕ) :
    digit (word <<< (width*count)) (count+i) = digit word i := by
  rw [←digit_drop]
  simp only [drop, Nat.shiftLeft_shiftRight]

private def expandRuns (mark : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | blocks+1, lane =>
    blend 32 (splat 32 (digit mark (min regularCount lane)))
      (expandRuns mark blocks (lane+1) <<< (width*32))

private theorem expandRuns_digit {mark blocks lane i : ℕ} (live : i<32*blocks) :
    digit (expandRuns mark blocks lane) i = digit mark (min regularCount (lane+i/32)) := by
  induction blocks generalizing lane i with
  | zero => omega
  | succ blocks ih =>
    rw [expandRuns, blend_eq, mix_get]
    by_cases first : i<32
    · rw [ite_eq_left first, digit_splat _ _ _ (digit_lt _ _),
        ite_eq_left first, Nat.div_eq_of_lt first, Nat.add_zero]
    · have inside : i-32 < 32*blocks := by omega
      rw [ite_eq_right first]
      calc
        _ = digit (expandRuns mark blocks (lane+1)) (i-32) := by
          rw [show i=32+(i-32) by omega, digit_shift]
          congr 1
          omega
        _ = _ := by
          rw [ih inside, show lane+1+(i-32)/32 = lane+i/32 by omega]

/-- Only the sparse lanes used by this page are read. A page of at most
128 addresses uses at most five run expansions. The last lane represents
the exceptional terminal address. -/
def denseMarkPage (start count mark : ℕ) : ℕ :=
  let aligned := start+31
  let skip := aligned%32
  let blocks := (skip+count+31)/32
  blend count (drop (expandRuns mark blocks (aligned/32)) skip) 0

theorem denseMarkPage_digit {start count mark i : ℕ} (live : i<count) :
    digit (denseMarkPage start count mark) i = digit mark (roundedIndex (start+i)) := by
  unfold denseMarkPage
  rw [blend_eq, mix_get, ite_eq_left live, digit_drop, expandRuns_digit (by omega)]
  unfold roundedIndex
  rw [show (start+31)/32+((start+31)%32+i)/32 = (start+i+31)/32 by omega]

theorem denseMarkPage_view {start count mark i : ℕ} (live : i<count) :
    view (denseMarkPage start count mark) i = view mark (roundedIndex (start+i)) := by
  simp only [view, denseMarkPage_digit live]

theorem denseMarkPage_round_view {start count mark i : ℕ} (live : i<count) :
    view (denseMarkPage start count mark) i = view mark (roundedIndex (round32 (start+i))) := by
  rw [denseMarkPage_view live, roundedIndex_round]

#print axioms denseMarkPage_digit
#print axioms denseMarkPage_round_view

end OppermannP2.CoupledLattice.Packed
