import OppermannP2.Analytic.ScoreSieveLevels
import OppermannP2.Analytic.ScoreSieveWordMasks

/-! The shared sift-level shift on the integer score grid. A skipped
column block contributes one interval, with both endpoints on the column
axis. The stopping row and the final rank share a lower endpoint. -/

namespace OppermannP2.ScoreSieveShiftedCaps

open Real EulerScoreLaw ScoreSieveLevels
open ScoreSieveMarked (grossHeight spatialHeight lastHeight)
open ScoreSieveWordMasks
open scoped Classical

noncomputable section

theorem gridLevel_shift (level : ℝ) (s : ℕ) :
    gridLevel (level - delta*s) = gridLevel level - s := by
  unfold gridLevel
  rw [show (level - delta*s) / delta = level/delta - (s:ℝ) by
    field_simp [show delta ≠ 0 by norm_num]]
  exact Nat.floor_sub_natCast _ _

theorem shift_size {L : ℝ} {u v : ℕ} (hu : u < ⌊L⌋₊+1) (hv : v < ⌊L⌋₊+1)
    (hL : 0 ≤ L) : delta * (u+v:ℕ) ≤ L/1000 := by
  have u_le : (u:ℝ) ≤ L := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hu)).trans (Nat.floor_le hL)
  have v_le : (v:ℝ) ≤ L := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hv)).trans (Nat.floor_le hL)
  push_cast
  norm_num [delta]
  linarith only [u_le, v_le]

theorem shiftedCaps_large {L t : ℝ} {s : ℕ} (height : 1000 ≤ L)
    (hi : t ≤ lastHeight) (shift : delta * s ≤ L/1000) :
    13 ≤ grossHeight*L-delta*s ∧ 13 ≤ markedExponent t*L-delta*s := by
  have h : (14/1000:ℝ) ≤ markedExponent t := by
    apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi]
  have b := mul_le_mul_of_nonneg_right h (show 0 ≤ L by linarith)
  constructor <;> norm_num [grossHeight] at * <;> linarith only [height, b, shift]

theorem shiftedPadding {L : ℝ} {u v : ℕ} (height : 1000 ≤ L)
    (hu : u < ⌊L⌋₊+1) (hv : v < ⌊L⌋₊+1) :
    base L + 2*(u+v) + 3 < ⌈1104*L⌉₊ + 4 := by
  have floorBound : (base L:ℝ) ≤ 1100*L := by
    unfold base gridLevel
    rw [show grossHeight*L/delta = 1100*L by norm_num [grossHeight, delta]; ring]
    exact Nat.floor_le (by positivity)
  have size := shift_size hu hv (show 0 ≤ L by linarith)
  have ceilBound := Nat.le_ceil (1104*L)
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast at size ⊢
  norm_num [delta] at size
  linarith only [floorBound, size, ceilBound]

/-- In a nonempty skipped column block, the smallest prime score
determines the greedy lower endpoint. The Rosser test determines the
upper endpoint from the same shifted prefix score. -/
theorem skipped_column {terminal charge : ℕ → ℤ} {c : List ℕ} {q : ℕ}
    (hq : q ∈ c) (smallest : ∀ p ∈ c, charge q ≤ charge p)
    (scores : ∀ p ∈ c, 0 ≤ charge p ∧ 0 ≤ terminal p) {checked : Bool}
    (tested : rank terminal charge checked c ≠ 0) (T B used rowScore shift : ℤ) :
    ((∀ p ∈ c, T-(rowScore+shift) < charge p) ∧
      LegendreP2.NestedWeights.accepted (fun b p => b-charge p)
        (fun b p => terminal p < b) (B-used-(rowScore+shift)) checked c) ↔
    T-charge q+1 ≤ rowScore+shift ∧ rowScore+shift ≤ B-used-rank terminal charge checked c := by
  rw [accepted_iff_rank scores]
  have lower : (∀ p ∈ c, T-(rowScore+shift) < charge p) ↔ T-charge q+1 ≤ rowScore+shift := by
    constructor
    · intro h
      have hq' := h q hq
      omega
    · intro h p hp
      have hp' := smallest p hp
      omega
  rw [lower]
  omega

theorem skipped_interval (lo hi x : ℤ) :
    (bit (lo ≤ x ∧ x ≤ hi):ℂ) = bit (lo ≤ hi) * (bit (x ≤ hi) - bit (x < lo)) := by
  by_cases h : lo ≤ hi
  · by_cases l : lo ≤ x
    · simp [bit, h, l, not_lt.mpr l]
    · have lx := lt_of_not_ge l
      simp [bit, h, l, lx, lx.le.trans h]
  · have impossible : ¬(lo ≤ x ∧ x ≤ hi) := fun i => h (i.1.trans i.2)
    simp [bit, h, impossible]

/-- The first stop, after selecting a prime of score `last`, yields an
interval in the shift whose endpoints use only the row. -/
theorem first_stop_interval (T slack last rowScore shift : ℤ) :
    (T-slack ≤ rowScore+shift ∧ rowScore+shift ≤ T ∧
      rowScore+shift-last < T-slack) ↔
      T-slack-rowScore ≤ shift ∧
      shift ≤ min T (T-slack+last-1)-rowScore := by omega

/-- If the preceding choice would not have stopped, the shared lower
endpoint is the larger of the stop and previous-block thresholds. The
final rank supplies a separate column-local upper endpoint. -/
theorem stopping_interval (lo rowCap colCap x : ℤ) :
    (bit (lo ≤ x ∧ x ≤ rowCap ∧ x ≤ colCap):ℂ) =
      (bit (lo ≤ rowCap):ℂ) * bit (lo ≤ colCap) *
        (bit (x ≤ rowCap) * bit (x ≤ colCap) - bit (x < lo)) := by
  by_cases l : lo ≤ x
  · have lx : ¬x < lo := not_lt.mpr l
    by_cases r : x ≤ rowCap <;> by_cases c : x ≤ colCap <;>
      simp [bit, l, lx, r, c, l.trans]
  · have lx : x < lo := lt_of_not_ge l
    by_cases r : lo ≤ rowCap <;> by_cases c : lo ≤ colCap
    · simp [bit, l, lx, r, c, lx.le.trans r, lx.le.trans c]
    · simp [bit, l, c]
    · simp [bit, l, r]
    · simp [bit, l, r]

#print axioms shiftedCaps_large
#print axioms shiftedPadding
#print axioms skipped_column
#print axioms skipped_interval
#print axioms first_stop_interval
#print axioms stopping_interval

end
end OppermannP2.ScoreSieveShiftedCaps
