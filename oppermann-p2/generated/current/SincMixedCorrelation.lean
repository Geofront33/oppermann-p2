import SincSecondMode
import OppermannP2.Analytic.HalfTentRectangle
import Batteries.Tactic.OpenPrivate

/-! Expand the two sides of a sinc correlation independently. A
single linear estimate lifts twice, so no four-way frequency split or
exchange of two improper integrals is needed. -/

namespace OppermannP2.SincSecondMode

open Finset Real LegendreP2.Bilinear
open private avg avg_sum avg_mul avg_norm from OppermannP2.Analytic.HalfTentRectangle
open scoped ComplexConjugate

noncomputable section

/-- The high-frequency scalar has been removed from the three phases. -/
def mixedCore (low : Bool) (x u : ℝ) : ℂ :=
  if low then normalizedMode x u
  else phase x/2-phase (x+u)/4-phase (x-u)/4

theorem mixedCore_neg (low : Bool) (x u : ℝ) :
    mixedCore low (-x) (-u) = conj (mixedCore low x u) := by
  cases low
  · simp only [mixedCore,Bool.false_eq_true,ite_false,map_sub,map_div₀,map_ofNat,←phase_neg]
    rw [show -x + -u = -(x+u) by ring,show -x - -u = -(x-u) by ring]
  · simp only [mixedCore,ite_true,normalizedMode,map_mul,Complex.conj_ofReal,phase_neg]
    have same : sincSquare (-u) = sincSquare u := by
      simp only [sincSquare,mul_neg,sin_neg,neg_div_neg_eq]
    rw [same]

theorem normalizedMode_high_core (x : ℝ) {u : ℝ} (hu : u ≠ 0) :
    normalizedMode x u = ((1/(π*u)^2:ℝ):ℂ)*mixedCore false x u := by
  rw [normalizedMode_three_phases x hu]
  unfold mixedCore
  simp only [Bool.false_eq_true,ite_false]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr hu]
  ring

theorem norm_sum_mixed {ι : Type*} (I : Finset ι) (low : Bool) (a : ι → ℂ) (x u : ι → ℝ)
    (nonzero : ∀ j ∈ I, u j ≠ 0) {B : ℝ}
    (bound : ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖∑ j ∈ I, a j*phase (x j+u j*t)‖ ≤ B) :
    ‖∑ j ∈ I, a j*mixedCore low (x j) (u j)‖ ≤ B := by
  cases low
  · let F (t : ℝ) := ∑ j ∈ I, a j*phase (x j+u j*t)
    have rewrite : (∑ j ∈ I, a j*mixedCore false (x j) (u j)) = F 0/2-F 1/4-F (-1)/4 := by
      unfold F
      simp only [mixedCore,Bool.false_eq_true,ite_false,mul_zero,add_zero,mul_one,mul_neg_one,←sub_eq_add_neg]
      rw [sum_div,sum_div,sum_div,←sum_sub_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    have h₀ := bound 0 (by norm_num)
    have h₁ := bound 1 (by norm_num)
    have hMinus := bound (-1) (by norm_num)
    change ‖F 0‖ ≤ B at h₀
    change ‖F 1‖ ≤ B at h₁
    change ‖F (-1)‖ ≤ B at hMinus
    rw [rewrite]
    calc
      _ ≤ ‖F 0/2‖+‖F 1/4‖+‖F (-1)/4‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ B/2+B/4+B/4 := by
        simp only [norm_div,Complex.norm_ofNat]
        exact add_le_add (add_le_add (div_le_div_of_nonneg_right h₀ (by norm_num))
          (div_le_div_of_nonneg_right h₁ (by norm_num))) (div_le_div_of_nonneg_right hMinus (by norm_num))
      _ = _ := by ring
  · let f (j : ι) (s t : ℝ) := a j*phase (x j+u j*(s-t))
    have rewrite : (∑ j ∈ I, a j*mixedCore true (x j) (u j)) = avg (fun s t => ∑ j ∈ I, f j s t) := by
      rw [avg_sum I f (fun j _ => by unfold f Function.uncurry phase; fun_prop)]
      apply sum_congr rfl
      intro j hj
      rw [mixedCore,ite_eq_left rfl, normalizedMode_average (x j) (nonzero j hj)]
      exact (avg_mul (a j) _).symm
    rw [rewrite]
    apply avg_norm
    intro s hs t ht
    exact bound (s-t) ⟨by linarith only [hs.1,ht.2],by linarith only [hs.2,ht.1]⟩

/-- A joint phase bound lifts to both choices of sinc representation on
each side, for the very same interval and weight. -/
theorem norm_sum_mixed_pair {ι : Type*} (I : Finset ι) (low₁ low₂ : Bool) (a : ι → ℂ)
    (x₁ u₁ x₂ u₂ : ι → ℝ) (nz₁ : ∀ j ∈ I, u₁ j ≠ 0) (nz₂ : ∀ j ∈ I, u₂ j ≠ 0)
    {B : ℝ} (bound : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ v ∈ Set.Icc (-1:ℝ) 1,
      ‖∑ j ∈ I, a j*phase (x₁ j+u₁ j*t)*phase (x₂ j+u₂ j*v)‖ ≤ B) :
    ‖∑ j ∈ I, a j*mixedCore low₁ (x₁ j) (u₁ j)*mixedCore low₂ (x₂ j) (u₂ j)‖ ≤ B := by
  have left (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      ‖∑ j ∈ I, a j*phase (x₁ j+u₁ j*t)*mixedCore low₂ (x₂ j) (u₂ j)‖ ≤ B :=
    norm_sum_mixed I low₂ (fun j => a j*phase (x₁ j+u₁ j*t)) x₂ u₂ nz₂ (bound t ht)
  have right (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      ‖∑ j ∈ I, (a j*mixedCore low₂ (x₂ j) (u₂ j))*phase (x₁ j+u₁ j*t)‖ ≤ B := by
    simpa only [mul_right_comm] using left t ht
  simpa only [mul_right_comm] using
    norm_sum_mixed I low₁ (fun j => a j*mixedCore low₂ (x₂ j) (u₂ j)) x₁ u₁ nz₁ right

#print axioms norm_sum_mixed_pair

end
end OppermannP2.SincSecondMode
