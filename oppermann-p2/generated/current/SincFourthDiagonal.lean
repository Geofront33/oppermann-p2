import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith

/-! The exact fourth-power diagonal. The zero frequency is represented
by the totalized quotient `0 / 0 = 0`, so the sum starts at frequency one
without needing to shift a series. -/

namespace OppermannP2.SincFourthDiagonal

open Real

noncomputable section

def term (T : ℝ) (n : ℕ) : ℝ :=
  (sin (π*(n:ℝ)/T) / (π*(n:ℝ)/T))^4

private theorem bernoulli_four_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 4)).eval x =
      x^4-2*x^3+x^2-1/30 := by
  have b3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have b4 : bernoulli 4 = -1/30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).trans bernoulli'_four
  norm_num [Polynomial.bernoulli_def, Finset.sum_range_succ, b3, b4,
    show Nat.choose 4 2 = 6 by decide]
  ring

private theorem cosine_four_hasSum {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasSum (fun n : ℕ => 1/(n:ℝ)^4 * cos (2*π*n*x))
      (-(π^4/3)*(x^4-2*x^3+x^2-1/30)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k:=2) (by decide) hx
  rw [show 2*2 = (4:ℕ) by decide, bernoulli_four_eval] at h
  convert h using 1
  norm_num [Nat.factorial_succ]
  ring

private theorem sine_four (x : ℝ) :
    sin x ^ 4 = (3-4*cos (2*x)+cos (4*x))/8 := by
  calc
    _ = (sin x^2)^2 := by ring
    _ = _ := by
      rw [sin_sq_eq_half_sub, show 4*x=2*(2*x) by ring, cos_two_mul (2*x)]
      ring

private theorem term_factor {T : ℝ} (Tpos : 0 < T) (n : ℕ) :
    term T n = (T/π)^4 * (1/(n:ℝ)^4) * sin (π*(n:ℝ)/T)^4 := by
  by_cases zero : n = 0
  · subst n
    simp [term]
  · have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast zero
    unfold term
    field_simp [Tpos.ne', pi_ne_zero, n0]

/-- For a period at least twice the autocorrelation support radius, the
positive-frequency sum is exactly the geometric value. -/
theorem hasSum_at_least_two {T : ℝ} (hT : 2 ≤ T) :
    HasSum (term T) (T/3-1/2) := by
  have Tpos : 0 < T := (by norm_num : (0:ℝ) < 2).trans_le hT
  have h1 : 1/T ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ Tpos).mpr (by linarith only [hT])⟩
  have h2 : 2/T ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ Tpos).mpr (by simpa only [one_mul] using hT)⟩
  have first := cosine_four_hasSum h1
  have second := cosine_four_hasSum h2
  have raw := (((hasSum_zeta_four.mul_left (3:ℝ)).sub (first.mul_left 4)).add second).mul_left
    ((T/π)^4/8)
  convert raw using 1
  · funext n
    rw [term_factor Tpos, sine_four, show 2*(π*(n:ℝ)/T)=2*π*n*(1/T) by ring,
      show 4*(π*(n:ℝ)/T)=2*π*n*(2/T) by ring]
    ring
  · field_simp [Tpos.ne', pi_ne_zero]
    ring

private theorem term_nonneg (T : ℝ) (n : ℕ) : 0 ≤ term T n := by
  unfold term
  positivity

private theorem term_domination {T : ℝ} (Tpos : 0 < T) (n : ℕ) :
    term T n ≤ (T/π)^4*(1/(n:ℝ)^4) := by
  rw [term_factor Tpos]
  have sine : sin (π*(n:ℝ)/T)^4 ≤ 1 := by
    calc
      _ = (sin (π*(n:ℝ)/T)^2)^2 := by ring
      _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (sq_nonneg _) (sin_sq_le_one _) 2
      _ = 1 := by norm_num
  exact (mul_le_mul_of_nonneg_left sine (by positivity)).trans_eq (mul_one _)

theorem summable_term {T : ℝ} (Tpos : 0 < T) : Summable (term T) :=
  Summable.of_nonneg_of_le (term_nonneg T) (term_domination Tpos)
    (hasSum_zeta_four.mul_left ((T/π)^4)).summable

theorem tsum_le_fourth {T : ℝ} (Tpos : 0 < T) : (∑' n, term T n) ≤ T^4/90 := by
  have majorant := hasSum_zeta_four.mul_left ((T/π)^4)
  calc
    _ ≤ ∑' n : ℕ, (T/π)^4*(1/(n:ℝ)^4) :=
      (summable_term Tpos).tsum_le_tsum (term_domination Tpos) majorant.summable
    _ = (T/π)^4*(π^4/90) := majorant.tsum_eq
    _ = _ := by field_simp [pi_ne_zero]

theorem tsum_le_min {T : ℝ} (Tpos : 0 < T) :
    (∑' n, term T n) ≤ min (T/3) (T^4/90) := by
  refine le_min ?_ (tsum_le_fourth Tpos)
  by_cases two : 2 ≤ T
  · rw [(hasSum_at_least_two two).tsum_eq]
    linarith
  · have cube := pow_le_pow_left₀ Tpos.le (le_of_not_ge two) 3
    apply (tsum_le_fourth Tpos).trans
    nlinarith only [mul_le_mul_of_nonneg_right cube Tpos.le, Tpos]

theorem sum_le_min {T : ℝ} (Tpos : 0 < T) (S : Finset ℕ) :
    (∑ n ∈ S, term T n) ≤ min (T/3) (T^4/90) :=
  ((summable_term Tpos).sum_le_tsum S (fun n _ => term_nonneg T n)).trans (tsum_le_min Tpos)

#print axioms hasSum_at_least_two
#print axioms sum_le_min

end
end OppermannP2.SincFourthDiagonal
