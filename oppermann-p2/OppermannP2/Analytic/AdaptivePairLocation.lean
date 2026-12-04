import OppermannP2.Analytic.WeightedAxisNorms
import Mathlib.Analysis.Convex.Mul

/-! Continuous majorant for the sum of the two product-bit occupancies. -/

namespace OppermannP2.AdaptivePairLocation

open Real intervalIntegral

noncomputable section

def weight (u : ℝ) : ℝ := max ((1/u)^2) ((u/2)^2)

def totalIntegral : ℝ := (5-2*√2)/3

def occupancyIntegral (s : ℝ) : ℝ :=
  (totalIntegral + ∫ u in 1..s, weight u)/s

theorem weight_nonneg (u : ℝ) : 0 ≤ weight u :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem weight_le_one {u : ℝ} (h : u ∈ Set.Icc 1 2) : weight u ≤ 1 := by
  have up : 0 < u := zero_lt_one.trans_le h.1
  apply max_le <;> conv_rhs => rw [← one_pow 2]
  · exact pow_le_pow_left₀ (by positivity) ((div_le_one up).mpr h.1) _
  · exact pow_le_pow_left₀ (by positivity) ((div_le_one (by norm_num : (0:ℝ)<2)).mpr h.2) _

theorem weight_continuousOn : ContinuousOn weight (Set.Ioi 0) := by
  unfold weight
  have h : ContinuousOn (fun x : ℝ => (1/x)^2) (Set.Ioi 0) :=
    (continuousOn_const.div continuousOn_id (fun _ hx => (Set.mem_Ioi.mp hx).ne')).pow _
  exact h.sup (by fun_prop)

private theorem root_pos : 0 < √(2:ℝ) := by positivity

private theorem root_le_two : √(2:ℝ) ≤ 2 := le_trans (le_of_lt sqrt_two_lt_three_halves) (by norm_num)

private theorem root_lower : (1.4142 : ℝ) ≤ √(2:ℝ) := by
  nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg (2:ℝ)]

theorem weight_low {u : ℝ} (up : 0 < u) (hi : u ≤ √2) : weight u = (1/u)^2 := by
  unfold weight
  apply max_eq_left
  apply pow_le_pow_left₀ (by positivity)
  apply (le_div_iff₀ up).mpr
  have hu : u^2 ≤ 2 := (sq_le_sq₀ up.le (sqrt_nonneg _)).mpr hi |>.trans_eq (sq_sqrt (by norm_num))
  nlinarith only [hu]

theorem weight_high {u : ℝ} (hu : √2 ≤ u) : weight u = (u/2)^2 := by
  unfold weight
  apply max_eq_right
  have up := root_pos.trans_le hu
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_iff₀ up).mpr
  have uu := (sq_le_sq₀ (sqrt_nonneg _) up.le).mpr hu
  rw [sq_sqrt (by norm_num)] at uu
  nlinarith only [uu]

theorem weight_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable weight MeasureTheory.volume a b :=
  (weight_continuousOn.mono (fun _ hx => lt_of_lt_of_le (lt_min ha hb) hx.1)).intervalIntegrable

private theorem integral_low {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ √2) :
    (∫ u in a..b, weight u) = 1/a-1/b := by
  have bp := ha.trans_le hab
  have nz : (0:ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  rw [integral_congr (g := fun u => u^(-2:ℝ)) (by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have up := ha.trans_le hu.1
    change weight u = u^(-2:ℝ)
    rw [weight_low up (hu.2.trans hb), div_pow, one_pow,
      show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, rpow_neg up.le, rpow_natCast, one_div])]
  rw [integral_rpow (Or.inr ⟨by norm_num, nz⟩)]
  rw [show (-2:ℝ)+1 = -1 by norm_num, rpow_neg bp.le, rpow_neg ha.le, rpow_one, rpow_one]
  ring

private theorem integral_high {a b : ℝ} (ha : √2 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, weight u) = (b^3-a^3)/12 := by
  rw [integral_congr (g := fun u : ℝ => u^2/4) (by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    rw [weight_high (ha.trans hu.1)]
    ring)]
  rw [integral_div, integral_pow]
  ring

private theorem inverse_root : 1/√(2:ℝ) = √2/2 := by
  field_simp [root_pos.ne']
  nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem integral_full : (∫ u in (1:ℝ)..2, weight u) = totalIntegral := by
  rw [← integral_add_adjacent_intervals (weight_integrable (by norm_num) root_pos)
    (weight_integrable root_pos (by norm_num))]
  rw [integral_low (by norm_num) one_lt_sqrt_two.le le_rfl, integral_high le_rfl root_le_two,
    inverse_root]
  unfold totalIntegral
  rw [show (√(2:ℝ))^3 = 2*√2 by rw [pow_succ, sq_sqrt (by norm_num)]]
  ring

private theorem occupancy_low {s : ℝ} (hs : 1 ≤ s) (hi : s ≤ √2) :
    occupancyIntegral s = (1+totalIntegral)/s-1/s^2 := by
  rw [occupancyIntegral, integral_low (by norm_num) hs hi]
  norm_num
  have sp := zero_lt_one.trans_le hs
  field_simp [sp.ne']
  ring

private theorem occupancy_high {s : ℝ} (hs : √2 ≤ s) :
    occupancyIntegral s = ((8-4*√2)/3)/s+s^2/12 := by
  have sp := root_pos.trans_le hs
  rw [occupancyIntegral,
    ← integral_add_adjacent_intervals (weight_integrable (by norm_num) root_pos)
      (weight_integrable root_pos sp), integral_low (by norm_num) one_lt_sqrt_two.le le_rfl,
    integral_high le_rfl hs, inverse_root]
  norm_num [totalIntegral]
  field_simp [sp.ne']
  have h : (√(2:ℝ))^3 = 2*√2 := by rw [pow_succ, sq_sqrt (by norm_num)]
  rw [h]
  ring

private theorem occupancy_low_bound {s : ℝ} (hs : 1 ≤ s) (hi : s ≤ √2) :
    occupancyIntegral s ≤ 0.743 := by
  rw [occupancy_low hs hi]
  have apos : 0 ≤ 1+totalIntegral := by unfold totalIntegral; linarith only [root_le_two]
  have abnd : 1+totalIntegral ≤ 1.7239 := by unfold totalIntegral; linarith only [root_lower]
  have sh : (1+totalIntegral)/s - 1/s^2 ≤ (1+totalIntegral)^2/4 := by
    rw [one_div, ← inv_pow, div_eq_mul_inv]
    nlinarith only [sq_nonneg (s⁻¹-(1+totalIntegral)/2)]
  exact sh.trans (by nlinarith only [pow_le_pow_left₀ apos abnd 2])

/-- The two integral contributions, after changing variables to their
product bits, have a common bound for every modulus position. -/
theorem occupancyIntegral_bound {s : ℝ} (hs : 1 ≤ s) (hi : s ≤ 2) :
    occupancyIntegral s ≤ 0.743 := by
  by_cases hlo : s ≤ √2
  · exact occupancy_low_bound hs hlo
  have high := le_of_not_ge hlo
  let c := ((8-4*√2)/3 : ℝ)
  have cn : 0 ≤ c := by unfold c; linarith only [root_le_two]
  have main : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => c/x+x^2/12) := by
    have h₁ := (convexOn_zpow (𝕜 := ℝ) (-1)).smul cn
    have h₂ := ((convexOn_pow (𝕜 := ℝ) 2).subset
      Set.Ioi_subset_Ici_self (convex_Ioi _)).smul (show (0:ℝ) ≤ 1/12 by norm_num)
    refine (h₁.add h₂).congr ?_
    intro x _
    simp [Pi.add_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [occupancy_high high]
  change c/s+s^2/12 ≤ _
  have mid : s ∈ segment ℝ (√2) 2 := by
    rw [segment_eq_Icc root_le_two]
    exact ⟨high, hi⟩
  apply (main.le_on_segment root_pos (by norm_num : (2:ℝ) ∈ Set.Ioi 0) mid).trans
  apply max_le
  · rw [← occupancy_high le_rfl]
    exact occupancy_low_bound one_lt_sqrt_two.le le_rfl
  · rw [← occupancy_high root_le_two, occupancyIntegral, integral_full]
    unfold totalIntegral
    linarith only [root_lower]

end

end OppermannP2.AdaptivePairLocation
