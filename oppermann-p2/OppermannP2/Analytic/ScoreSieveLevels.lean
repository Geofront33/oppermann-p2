import OppermannP2.Analytic.ScoreSieveFirstLayer
import OppermannP2.Analytic.ScoreSieveMarkedIntegral
import OppermannP2.Analytic.TentTailCount

/-! One physical level rule is used for both the Euler-product
parameter and the modulus cutoff. -/

namespace OppermannP2.ScoreSieveLevels

open Real TentTailCount
open EulerScoreLaw ScoreSieveFirstLayer
open ScoreSieveMarked (ordinaryHeight grossHeight spatialHeight lastHeight)

noncomputable section

abbrev ratio : ℝ := 2491/2500

def gridLevel (level : ℝ) : ℕ := ⌊level/delta⌋₊
def markedExponent (t : ℝ) : ℝ := min (grossHeight-t) (2*(spatialHeight-t))
def base (L : ℝ) : ℕ := gridLevel (grossHeight*L)
def marked (L : ℝ) (p : ℕ) : ℕ := gridLevel (markedExponent (log p/L) * L)

theorem level_bounds {level : ℝ} (nonneg : 0 ≤ level) :
    level-delta < (gridLevel level:ℝ)*delta ∧ (gridLevel level:ℝ)*delta ≤ level := by
  have dp : 0 < delta := by norm_num
  have lo := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one (level/delta))
  have hi := (le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg nonneg dp.le))
  refine ⟨?_, hi⟩
  unfold gridLevel
  dsimp [delta] at lo ⊢
  linarith only [lo]

theorem level_positive {level : ℝ} (large : 13 ≤ level) : 0 < gridLevel level := by
  have lower := (level_bounds (by linarith only [large])).1
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at lower
  norm_num at lower
  linarith only [large, lower]

/-- The base level bounds each marked level and leaves space for the
two sentinels used by the comparison masks. -/
theorem marked_le_base {L : ℝ} (lp : 0 < L) {p : ℕ} (pPos : 1 ≤ p) : marked L p ≤ base L := by
  unfold marked base gridLevel
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ (by norm_num : 0 ≤ delta)
  have diff : (0:ℝ) ≤ log p / L := div_nonneg (log_nonneg (by exact_mod_cast pPos)) lp.le
  have h : markedExponent (log p/L) ≤ grossHeight :=
    (min_le_left ..).trans (sub_le_self _ diff)
  exact mul_le_mul_of_nonneg_right h lp.le

theorem base_with_sentinels_lt_at_1000 {L : ℝ} (height : 1000 ≤ L) : base L + 2 < ⌈1104 * L⌉₊ := by
  have floorBound : (base L:ℝ) ≤ 1100 * L := by
    unfold base gridLevel
    have eq : grossHeight * L / delta = 1100 * L := by norm_num [grossHeight,delta]; ring
    rw [eq]
    exact Nat.floor_le (by positivity)
  apply Nat.lt_ceil.mpr
  push_cast
  linarith only [height,floorBound]

theorem base_with_sentinels_lt {L : ℝ} (height : 1430 ≤ L) : base L + 2 < ⌈1104 * L⌉₊ :=
  base_with_sentinels_lt_at_1000 (by linarith only [height])

theorem parameter_at_1000 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) {level : ℝ} (large : 13 ≤ level) :
    ratio * (level/(ordinaryHeight * logReference n)) ≤ scoreParam (cutoff n) (gridLevel level) := by
  let D := ordinaryHeight * logReference n
  let V := Volume.sieveVolume (cutoff n)
  have lp : 0 < level := by linarith only [large]
  have dp : 0 < D := by dsimp [D]; norm_num at height ⊢; linarith only [height]
  have low := (level_bounds lp.le).1
  have density : (0.56:ℝ) ≤ V*D := by
    rw [show (0.56:ℝ) = 14/25 by norm_num]
    exact (volume_lower_at_1000 theta height).le
  have trim : (1-delta/13)*level ≤ (gridLevel level:ℝ)*delta := by
    have allowance : delta ≤ delta/13*level := by
      have h := mul_le_mul_of_nonneg_left large (by norm_num : 0 ≤ delta/13)
      norm_num at h ⊢
      linarith only [h]
    dsimp [delta] at low allowance ⊢
    linarith only [low,allowance]
  apply le_of_mul_le_mul_right (a := D) _ dp
  calc
    ratio * (level/D) * D = ratio*level := by field_simp
    _ ≤ (1-delta/13)*0.56/constant*level := by
      apply mul_le_mul_of_nonneg_right _ lp.le
      norm_num
    _ = ((1-delta/13)*level)*0.56/constant := by ring
    _ ≤ ((gridLevel level:ℝ)*delta)*(V*D)/constant := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul trim density (by norm_num) (by positivity)
    _ = scoreParam (cutoff n) (gridLevel level) * D := by
      unfold scoreParam
      dsimp only [V]
      ring

theorem parameter {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1430 ≤ logReference n) {level : ℝ} (large : 13 ≤ level) :
    ratio * (level/(ordinaryHeight * logReference n)) ≤ scoreParam (cutoff n) (gridLevel level) :=
  parameter_at_1000 theta (by linarith only [height]) large

theorem marked_exponent_bounds_at_1000 {L t : ℝ} (height : 1000 ≤ L)
    (lo : ordinaryHeight ≤ t) (hi : t ≤ lastHeight) :
    13 ≤ markedExponent t*L ∧
    0 < markedExponent t/ordinaryHeight ∧ markedExponent t/ordinaryHeight ≤ 3.5 := by
  have e : (13/1000:ℝ) ≤ markedExponent t := by
    apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi]
  have ep : 0 < markedExponent t := (by norm_num : (0:ℝ) < 13/1000).trans_le e
  refine ⟨?_, div_pos ep (by norm_num), ?_⟩
  · calc
      13 = (13/1000:ℝ)*1000 := by norm_num
      _ ≤ markedExponent t * L := mul_le_mul e height (by norm_num) ep.le
  · apply (div_le_iff₀ (by norm_num : 0 < ordinaryHeight)).mpr
    have first : markedExponent t ≤ grossHeight-t := min_le_left _ _
    norm_num at lo first ⊢
    linarith only [lo, first]

theorem marked_exponent_bounds {L t : ℝ} (height : 1430 ≤ L)
    (lo : ordinaryHeight ≤ t) (hi : t ≤ lastHeight) :
    13 ≤ markedExponent t*L ∧
    0 < markedExponent t/ordinaryHeight ∧ markedExponent t/ordinaryHeight ≤ 3.5 :=
  marked_exponent_bounds_at_1000 (by linarith only [height]) lo hi

#print axioms level_bounds
#print axioms parameter
#print axioms marked_exponent_bounds
#print axioms marked_le_base
#print axioms base_with_sentinels_lt

end
end OppermannP2.ScoreSieveLevels
