import OppermannP2.Analytic.JointDusart

/-! The actual implicit cutpoints use only the reciprocal estimate above
`2^25`. Both endpoint errors use the same constant. -/

namespace OppermannP2.JointDusart

open LegendreP2.Cutpoints
open LegendreP2.DusartReduction
open ExplicitPrimeEstimates (ThetaRoot)

noncomputable section

private theorem edge_at_start : edge 3200 = (2^25:ℕ) := by
  norm_num [edge, show (3200:ℝ)/128=(25:ℕ) by norm_num, Real.rpow_natCast]

private theorem edge_monotone : Monotone edge := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right h (by norm_num))

theorem mass_edge_of_theta (root : ThetaRoot) (tail : TailTheta) {u : ℝ} (hu : 3200 ≤ u) :
    |mass (2^25) ⌊edge u⌋₊ - target u| < 1/12001 := by
  have logTwo : 0 < Real.log 2 := by positivity
  have edgeLog (v : ℝ) : Real.log (edge v) = v/128 * Real.log 2 :=
    Real.log_rpow (by norm_num) _
  have logLower (v : ℝ) (hv : 3200 ≤ v) : 25*(0.69:ℝ) ≤ Real.log (edge v) := by
    rw [edgeLog]
    have bound := mul_le_mul_of_nonneg_right (show (25:ℝ) ≤ v/128 by linarith) logTwo.le
    linarith only [bound, Real.log_two_gt_d9]
  have toleranceBound (v : ℝ) (hv : 3200 ≤ v) :
      tolerance (edge v) ≤ (1/5:ℝ)/(25*0.69)^3 := by
    unfold tolerance
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) (logLower v hv) 3
  have estimate (v : ℝ) (hv : 3200 ≤ v) :
      |D (edge v)-mertens| ≤ (1/5:ℝ)/(25*0.69)^3 := by
    apply (reciprocal_estimate_25 root tail (edge v) ?_).trans (toleranceBound v hv)
    calc
      lowerHeight = edge 3200 := by rw [edge_at_start]; norm_num [lowerHeight]
      _ ≤ _ := edge_monotone hv
  have differenceLog :
      Real.log (Real.log (edge u)) - Real.log (Real.log (edge 3200)) = target u := by
    rw [edgeLog, edgeLog, ← Real.log_div (by positivity) (by positivity)]
    unfold target
    congr 1
    field_simp
  have a := abs_le.mp (estimate u hu)
  have b := abs_le.mp (estimate 3200 le_rfl)
  simp only [D] at a b
  rw [edge_at_start, Nat.floor_natCast] at b
  rw [edge_at_start] at differenceLog
  unfold mass
  have budget : 2*((1/5:ℝ)/(25*0.69)^3) < 1/12001 := by norm_num
  rw [← differenceLog]
  exact abs_lt.mpr ⟨by linear_combination a.1 + b.2 + budget,
    by linear_combination a.2 + b.1 + budget⟩

/-- Locate the reciprocal-mass cut using its anchored deviation. -/
theorem locate_score_of_mass_bound
    (bound : ∀ {u : ℝ}, 3200 ≤ u → |mass (2^25) ⌊edge u⌋₊ - target u| < 1/12001)
    {v b : ℝ}
    (low : 3200 ≤ v-b) (positive : 0 < v) (step : v/12000 ≤ b) :
    edge (v-b) < cut (2^25) (target v) ∧
      (cut (2^25) (target v):ℝ) ≤ edge (v+b) := by
  have bp : 0 < b := by linarith
  have minus : 0 < v-b := by linarith
  have plus : 0 < v+b := by linarith
  have high : 3200 ≤ v+b := by linarith
  have left := abs_lt.mp (bound low)
  have right := abs_lt.mp (bound high)
  have logSmall {x : ℝ} (xp : 0 < x) (x₁ : x < 1) :
      Real.log x < x-1 := Real.log_lt_sub_one_of_pos xp x₁.ne
  have logLeft := logSmall (div_pos minus positive) ((div_lt_one positive).mpr (by linarith))
  have logRight := logSmall (div_pos positive plus) ((div_lt_one plus).mpr (by linarith))
  have capLeft : (v-b)/v - 1 ≤ -(1/12001:ℝ) := by
    have h : (v-b)/v ≤ 1-1/12001 := (div_le_iff₀ positive).mpr (by linarith)
    linarith
  have capRight : v/(v+b) - 1 ≤ -(1/12001:ℝ) := by
    have h : v/(v+b) ≤ 1-1/12001 := (div_le_iff₀ plus).mpr (by linarith)
    linarith
  rw [Real.log_div minus.ne' positive.ne'] at logLeft
  rw [Real.log_div positive.ne' plus.ne'] at logRight
  apply locate
  · rw [← edge_at_start]
    exact edge_monotone high
  · unfold target at *
    rw [Real.log_div minus.ne' (by norm_num)] at left
    rw [Real.log_div positive.ne' (by norm_num)]
    linear_combination left.2 + logLeft + capLeft
  · unfold target at *
    rw [Real.log_div plus.ne' (by norm_num)] at right
    rw [Real.log_div positive.ne' (by norm_num)]
    exact le_of_lt (by linear_combination right.1 + logRight + capRight)

/-- Locate the actual reciprocal-mass cut with the established theta bounds. -/
theorem locate_score_of_theta (root : ThetaRoot) (tail : TailTheta) {v b : ℝ}
    (low : 3200 ≤ v-b) (positive : 0 < v) (step : v/12000 ≤ b) :
    edge (v-b) < cut (2^25) (target v) ∧
      (cut (2^25) (target v):ℝ) ≤ edge (v+b) :=
  locate_score_of_mass_bound (mass_edge_of_theta root tail) low positive step

end

end OppermannP2.JointDusart
