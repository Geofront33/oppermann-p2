import OppermannP2.Analytic.ExplicitPrimeEstimates
import Batteries.Tactic.OpenPrivate

/-! Endpoint-inclusive reciprocal mass for the narrow prime intervals
of the clipped column, starting at natural-log height 80. -/

namespace OppermannP2.ScoreSieveNarrowPrimeMass

open Real Finset LegendreP2.Cutpoints LegendreP2.DyadicPrimeMass
open ExplicitPrimeEstimates (reciprocal_difference reciprocalRadius)
open LegendreP2.DusartReduction (D)
open private mass_inclusive radius_le_inverse_cube from OppermannP2.Analytic.ExplicitPrimeEstimates

noncomputable section

/-- Reciprocal mass of any prime subset of the inclusive interval
with log endpoints (a,b). The additive error includes the possible
prime exactly at the left endpoint. -/
theorem prime_interval_log_mass (theta : Theta4) {a b : ℝ}
    (left : 80 ≤ a) (ordered : a ≤ b) (P : Finset ℕ)
    (support : ∀ p ∈ P, p.Prime ∧ exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp b) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ log (b/a) + 2/a^3 := by
  have ap : 0 < a := lt_of_lt_of_le (by norm_num) left
  have bp : 0 < b := ap.trans_le ordered
  have ae : (2:ℝ) ≤ exp a := by linarith only [add_one_le_exp a, left]
  let N := ⌈a^3⌉₊
  have npos : 0 < N := Nat.ceil_pos.mpr (pow_pos ap 3)
  have nfit : (N:ℝ) ≤ exp a := by
    have ceil := Nat.ceil_lt_add_one (pow_nonneg ap.le 3)
    change (N:ℝ) < a^3+1 at ceil
    have series := pow_div_factorial_le_exp a ap.le 4
    norm_num [Nat.factorial_succ] at series
    have cube : (1:ℝ) ≤ a^3 := one_le_pow₀ (by linarith only [left] : 1 ≤ a)
    nlinarith only [ceil, series, cube, mul_nonneg (show 0 ≤ a - 80 by linarith only [left]) (pow_nonneg ap.le 3)]
  have bin := mass_inclusive P (exp_le_exp.mpr ordered) npos nfit support
  have el : 4 ≤ log (exp a) := by rw [log_exp]; linarith only [left]
  have est := (abs_le.mp (reciprocal_difference theta ae el (exp_le_exp.mpr ordered))).2
  simp only [D, log_exp] at est
  have radius : reciprocalRadius a ≤ 1/a^3 :=
    radius_le_inverse_cube (L₀ := 80) (by norm_num) left (by norm_num)
  have inv := inv_anti₀ (pow_pos ap 3) (Nat.le_ceil (a^3))
  change (N:ℝ)⁻¹ ≤ (a^3)⁻¹ at inv
  rw [one_div] at radius
  rw [log_div bp.ne' ap.ne', div_eq_mul_inv]
  linarith only [bin, est, radius, inv]

/-- The same estimate in the normalized shell variables. -/
theorem prime_bin (theta : Theta4) {L i j : ℝ} (P : Finset ℕ) (Lpos : 0 < L)
    (order : i ≤ j) (lower : 80 ≤ i*L)
    (support : ∀ p ∈ P, p.Prime ∧ exp (i*L) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (j*L)) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ log (j/i) + 2/(i*L)^3 := by
  rw [show (j/i) = (j*L)/(i*L) by
    have ip : 0 < i := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) lower) Lpos.le
    field_simp]
  exact prime_interval_log_mass theta lower (mul_le_mul_of_nonneg_right order Lpos.le) P support

/-- A log window specified by its left edge and nonnegative width. -/
theorem prime_short_band (theta : Theta4) {a width : ℝ}
    (left : 80 ≤ a) (widthNonneg : 0 ≤ width) (P : Finset ℕ)
    (support : ∀ p ∈ P, p.Prime ∧ exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (a+width)) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ log (1+width/a) + 2/a^3 := by
  have ap : 0 < a := lt_of_lt_of_le (by norm_num) left
  rw [← div_self ap.ne', ← add_div]
  exact prime_interval_log_mass theta left (le_add_of_nonneg_right widthNonneg) P support

#print axioms prime_interval_log_mass
#print axioms prime_bin
#print axioms prime_short_band

end
end OppermannP2.ScoreSieveNarrowPrimeMass
