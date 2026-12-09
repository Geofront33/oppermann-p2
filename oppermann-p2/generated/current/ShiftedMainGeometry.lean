import OppermannP2.Analytic.ScoreSieveShiftedHarmonic

/-! The score normalization uses only the Euler product and one lower
bound for the shifted grid levels. -/

namespace OppermannP2.ShiftedMainGeometry

open Real TentTailCount
open EulerScoreLaw (delta constant)
open ScoreSieveLevels (gridLevel markedExponent level_bounds ratio)
open ScoreSieveFirstLayer (scoreParam)
open ScoreSieveMarked (ordinaryHeight grossHeight lastHeight)

noncomputable section

theorem volume_lower_at_846 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 846 ≤ logReference n) :
    (14/25:ℝ) < Volume.sieveVolume (cutoff n)*((31/250:ℝ)*logReference n) := by
  have large : (2:ℝ)^22 ≤ cutoff n := by
    rw [← exp_log (by positivity : (0:ℝ)<(2:ℝ)^22),log_pow]
    apply exp_le_exp.mpr
    norm_num
    linarith only [log_two_lt_d9,height]
  have bound := ExplicitPrimeEstimates.density theta large
  rwa [show log (cutoff n) = (31/250 : ℝ)*logReference n from log_exp _] at bound

theorem volume_lower_at_866 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 866 ≤ logReference n) :
    (14/25:ℝ) < Volume.sieveVolume (cutoff n)*((31/250:ℝ)*logReference n) :=
  volume_lower_at_846 theta (by linarith only [height])

theorem volume_lower_at_900 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 900 ≤ logReference n) :
    (14/25:ℝ) < Volume.sieveVolume (cutoff n)*((31/250:ℝ)*logReference n) :=
  volume_lower_at_866 theta (by linarith only [height])

theorem volume_lower_at_968 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) :
    (14/25:ℝ) < Volume.sieveVolume (cutoff n)*((31/250:ℝ)*logReference n) :=
  volume_lower_at_866 theta (by linarith only [height])

/-- The score parameter may be reused with any proved volume input. -/
theorem parameter_of_volume_with {n : ℕ} (lp : 0 < logReference n)
    (density : (0.56:ℝ) ≤ Volume.sieveVolume (cutoff n)*(ordinaryHeight*logReference n))
    {level floor factor : ℝ} (floorPos : 0 < floor) (large : floor ≤ level)
    (safe : factor ≤ (1-delta/floor)*0.56/constant) :
    factor*(level/(ordinaryHeight*logReference n)) ≤ scoreParam (cutoff n) (gridLevel level) := by
  let D := ordinaryHeight*logReference n
  let V := Volume.sieveVolume (cutoff n)
  have lev : 0 < level := floorPos.trans_le large
  have dp : 0 < D := by unfold D; positivity
  have low := (level_bounds lev.le).1
  have trim : (1-delta/floor)*level ≤ (gridLevel level:ℝ)*delta := by
    have allowance : delta ≤ delta/floor*level := by
      have h := mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ delta/floor)
      convert h using 1
      field_simp
    dsimp [delta] at low allowance ⊢
    linarith only [low,allowance]
  apply le_of_mul_le_mul_right (a := D) _ dp
  calc
    factor*(level/D)*D = factor*level := by field_simp
    _ ≤ (1-delta/floor)*0.56/constant*level := by
      exact mul_le_mul_of_nonneg_right safe lev.le
    _ = ((1-delta/floor)*level)*0.56/constant := by ring
    _ ≤ ((gridLevel level:ℝ)*delta)*(V*D)/constant := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul trim density (by norm_num) (by positivity)
    _ = scoreParam (cutoff n) (gridLevel level)*D := by
      unfold scoreParam
      dsimp only [V]
      ring

theorem parameter_of_volume {n : ℕ} (lp : 0 < logReference n)
    (density : (0.56:ℝ) ≤ Volume.sieveVolume (cutoff n)*(ordinaryHeight*logReference n))
    {level : ℝ} (large : 12.07 ≤ level) :
    ratio*(level/(ordinaryHeight*logReference n)) ≤ scoreParam (cutoff n) (gridLevel level) :=
  parameter_of_volume_with lp density (by norm_num : (0:ℝ) < 12.07) large (by norm_num)

abbrev markedRatio : ℝ := 0.996399

theorem marked_parameter_at_846 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 846 ≤ logReference n) {level : ℝ} (large : 11.79 ≤ level) :
    markedRatio*(level/(ordinaryHeight*logReference n)) ≤ scoreParam (cutoff n) (gridLevel level) :=
  parameter_of_volume_with (by linarith only [height])
    (by simpa only [show (0.56:ℝ)=14/25 by norm_num] using (volume_lower_at_846 theta height).le)
    (by norm_num : (0:ℝ) < 11.79) large (by norm_num)

theorem marked_cap_at_846 {L t : ℝ} {s : ℕ} (height : 846 ≤ L)
    (hi : t ≤ lastHeight) (shift : delta*s ≤ L/1000) : 11.79 ≤ markedExponent t*L-delta*s := by
  have lower : (0.01494:ℝ) ≤ markedExponent t := by
    apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi]
  have scaled := mul_le_mul_of_nonneg_right lower (show 0 ≤ L by linarith only [height])
  linarith only [height,scaled,shift]

theorem parameter_at_866 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 866 ≤ logReference n) {level : ℝ} (large : 12.07 ≤ level) :
    ratio*(level/(ordinaryHeight*logReference n)) ≤ scoreParam (cutoff n) (gridLevel level) :=
  parameter_of_volume (by linarith only [height])
    (by simpa only [show (0.56:ℝ)=14/25 by norm_num] using (volume_lower_at_866 theta height).le)
    large

/-- Use the exact reserve at the last marked exponent. -/
theorem shifted_caps_large_at_866 {L t : ℝ} {s : ℕ} (height : 866 ≤ L)
    (hi : t ≤ lastHeight) (shift : delta*s ≤ L/1000) :
    12.07 ≤ grossHeight*L-delta*s ∧ 12.07 ≤ markedExponent t*L-delta*s := by
  have d : (0.01494:ℝ) ≤ markedExponent t := by
    apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi]
  have scaled := mul_le_mul_of_nonneg_right d (show 0 ≤ L by linarith only [height])
  constructor <;> norm_num at * <;> linarith only [height,scaled,shift]

theorem parameter_at_968 {n : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) {level : ℝ} (large : 13 ≤ level) :
    ratio*(level/(ordinaryHeight*logReference n)) ≤ scoreParam (cutoff n) (gridLevel level) :=
  parameter_at_866 theta (by linarith only [height]) (by linarith only [large])

theorem shifted_caps_large_at_968 {L t : ℝ} {s : ℕ} (height : 968 ≤ L)
    (hi : t ≤ lastHeight) (shift : delta*s ≤ L/1000) :
    13 ≤ grossHeight*L-delta*s ∧ 13 ≤ markedExponent t*L-delta*s := by
  have d : (0.0149:ℝ) ≤ markedExponent t := by
    apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi]
  have scaled := mul_le_mul_of_nonneg_right d (show 0 ≤ L by linarith only [height])
  constructor <;> norm_num at * <;> linarith only [height,scaled,shift]

theorem positive_grid_of_delta_lt {level : ℝ} (large : delta < level) : 0 < gridLevel level := by
  have lower := (level_bounds ((by norm_num : 0 ≤ delta).trans large.le)).1
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at lower
  norm_num [delta] at lower large
  linarith only [large,lower]

theorem positive_grid_at_12_07 {level : ℝ} (large : 12.07 ≤ level) : 0 < gridLevel level :=
  positive_grid_of_delta_lt ((by norm_num : delta < 12.07).trans_le large)

#print axioms marked_parameter_at_846
#print axioms parameter_at_866
#print axioms shifted_caps_large_at_866

end
end OppermannP2.ShiftedMainGeometry
