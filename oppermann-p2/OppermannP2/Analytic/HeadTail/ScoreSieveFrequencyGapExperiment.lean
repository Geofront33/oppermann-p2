import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyCauchyExperiment

/-! Pointwise bound for reciprocal phases after the simultaneous-
frequency square expansion. The inverse term uses the integer gap
at least one; no progression-average estimate is necessary. -/

namespace OppermannP2.ScoreSieveFrequencyGapExperiment

open Finset Real LegendreP2.Bilinear
open scoped ComplexConjugate

private theorem phase_abs_norm (M : ℕ) (C : ℝ) : ‖innerSum M C‖ = ‖innerSum M |C|‖ := by
  by_cases cp : 0 ≤ C
  · rw [abs_of_nonneg cp]
  · rw [abs_of_neg (lt_of_not_ge cp)]
    have even : innerSum M (-C) = conj (innerSum M C) := by
      unfold innerSum
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [neg_div]
      simpa [phase] using (phase_difference 0 (C/(i:ℝ))).symm
    rw [even,Complex.norm_conj]

/-- Off the equal-rational-frequency diagonal, natural cross-products
supply the lower bound and the dyadic supports supply the upper one. -/
theorem frequency_gap_bounds {N K n₁ n₂ h₁ h₂ : ℕ} {X t : ℝ}
    (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (n₁l : N ≤ n₁) (n₁u : n₁ < 2*N) (n₂l : N ≤ n₂) (n₂u : n₂ < 2*N)
    (h₁u : h₁ < 2*K) (h₂u : h₂ < 2*K) (neq : h₁*n₂ ≠ h₂*n₁) :
    X/(8*(N:ℝ)^2) ≤ |t*((h₁:ℝ)/n₁-(h₂:ℝ)/n₂)| ∧
      |t*((h₁:ℝ)/n₁-(h₂:ℝ)/n₂)| ≤ 2*K*X/N := by
  have tp : 0 < t := (by positivity : 0 < X/2).trans_le tl
  have Np : (0:ℝ) < N := by exact_mod_cast np
  have n₁p : (0:ℝ) < n₁ := by exact_mod_cast np.trans_le n₁l
  have n₂p : (0:ℝ) < n₂ := by exact_mod_cast np.trans_le n₂l
  rw [abs_mul,abs_of_pos tp]
  constructor
  · have gap : 1 ≤ |(h₁:ℝ)*n₂-(h₂:ℝ)*n₁| := by
      rcases lt_or_gt_of_ne neq with h|h
      · have z : (h₁:ℝ)*n₂+1 ≤ (h₂:ℝ)*n₁ := by
          exact_mod_cast (show h₁*n₂+1 ≤ h₂*n₁ by omega)
        rw [abs_of_nonpos (by linarith only [z])]
        linarith only [z]
      · have z : (h₂:ℝ)*n₁+1 ≤ (h₁:ℝ)*n₂ := by
          exact_mod_cast (show h₂*n₁+1 ≤ h₁*n₂ by omega)
        rw [abs_of_nonneg (by linarith only [z])]
        linarith only [z]
    have rewrite : (h₁:ℝ)/n₁-(h₂:ℝ)/n₂ = ((h₁:ℝ)*n₂-(h₂:ℝ)*n₁)/((n₁:ℝ)*n₂) := by
      field_simp
    rw [rewrite,abs_div,abs_of_pos (mul_pos n₁p n₂p)]
    have n₁R : (n₁:ℝ) ≤ 2*N := by exact_mod_cast n₁u.le
    have n₂R : (n₂:ℝ) ≤ 2*N := by exact_mod_cast n₂u.le
    have nn : (n₁:ℝ)*n₂ ≤ 4*(N:ℝ)^2 := by
      have le := mul_le_mul n₁R n₂R n₂p.le (by positivity)
      nlinarith only [le]
    calc
      _ = (X/2)*(1/(4*(N:ℝ)^2)) := by ring
      _ ≤ t*(1/((n₁:ℝ)*n₂)) := mul_le_mul tl
        (div_le_div_of_nonneg_left (by norm_num) (mul_pos n₁p n₂p) nn)
        (by positivity) tp.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right gap (by positivity)) tp.le
  · have hi₁ : (h₁:ℝ)/n₁ ≤ 2*K/N := by
      have h : (h₁:ℝ) ≤ 2*K := by exact_mod_cast h₁u.le
      exact (div_le_div_of_nonneg_right h n₁p.le).trans
        (div_le_div_of_nonneg_left (by positivity) Np (by exact_mod_cast n₁l))
    have hi₂ : (h₂:ℝ)/n₂ ≤ 2*K/N := by
      have h : (h₂:ℝ) ≤ 2*K := by exact_mod_cast h₂u.le
      exact (div_le_div_of_nonneg_right h n₂p.le).trans
        (div_le_div_of_nonneg_left (by positivity) Np (by exact_mod_cast n₂l))
    have diff : |(h₁:ℝ)/n₁-(h₂:ℝ)/n₂| ≤ 2*K/N := by
      apply abs_le.mpr
      exact ⟨by linarith only [hi₂,show (0:ℝ) ≤ h₁/n₁ by positivity],
        by linarith only [hi₁,show (0:ℝ) ≤ h₂/n₂ by positivity]⟩
    exact (mul_le_mul tu diff (abs_nonneg _) xp.le).trans_eq (by ring)

/-- The two raw reciprocal terms for the simultaneous-frequency estimate.
The secondary term has linear frequency growth after taking Cauchy. -/
theorem correlation_cap {M N K n₁ n₂ h₁ h₂ : ℕ} {X t : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (n₁l : N ≤ n₁) (n₁u : n₁ < 2*N) (n₂l : N ≤ n₂) (n₂u : n₂ < 2*N)
    (h₁u : h₁ < 2*K) (h₂u : h₂ < 2*K) (neq : h₁*n₂ ≠ h₂*n₁) :
    ‖innerSum M (t*((h₁:ℝ)/n₁-(h₂:ℝ)/n₂))‖ ≤
      32*sqrt (2*K*X/(M*N)) + 16*M*sqrt (8*M*(N:ℝ)^2/X) := by
  obtain ⟨lo,hi⟩ := frequency_gap_bounds np xp tl tu n₁l n₁u n₂l n₂u h₁u h₂u neq
  let C := |t*((h₁:ℝ)/n₁-(h₂:ℝ)/n₂)|
  have cp : 0 < C := (by positivity : 0 < X/(8*(N:ℝ)^2)).trans_le lo
  rw [phase_abs_norm]
  refine (reciprocal_van_der_corput mp cp).trans ?_
  change 32*sqrt (C/M)+16*M/sqrt (C/M) ≤ _
  have h₁ := sqrt_le_sqrt (div_le_div_of_nonneg_right hi (Nat.cast_nonneg M))
  rw [div_div, mul_comm (N:ℝ) M] at h₁
  have h₂ := sqrt_le_sqrt (div_le_div_of_nonneg_right lo (Nat.cast_nonneg M))
  rw [div_div] at h₂
  apply add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have l0 : 0 < sqrt (X/(8*(N:ℝ)^2*M)) := sqrt_pos.mpr (by positivity)
  have h := div_le_div_of_nonneg_left (show 0 ≤ (16:ℝ)*M by positivity) l0 h₂
  refine h.trans_eq ?_
  rw [sqrt_div xp.le]
  calc
    _ = 16*M*(sqrt (8*(N:ℝ)^2*M)/sqrt X) := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    _ = _ := by
      rw [←sqrt_div (by positivity : 0 ≤ 8*(N:ℝ)^2*M)]
      congr 3
      ring

#print axioms frequency_gap_bounds
#print axioms correlation_cap

end OppermannP2.ScoreSieveFrequencyGapExperiment
