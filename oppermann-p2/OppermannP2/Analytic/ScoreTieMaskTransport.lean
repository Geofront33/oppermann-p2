module

public import OppermannP2.Analytic.ScoreTieFourierCost
public import LegendreP2.ComparisonHalfInversion

@[expose] public section

namespace OppermannP2.ScoreTie

open Finset LegendreP2.Comparison LegendreP2.Comparison.Half
open scoped BigOperators

noncomputable section

/-- Finite separated coefficients transport the rectangle bound with their
sum of absolute values. -/
theorem transport_separated {α β ι : Type*} (A : Finset α) (B : Finset β)
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S)
    (I : Finset ι) (c : ι → ℂ) (f : ι → α → ℂ) (g : ι → β → ℂ)
    (hf : ∀ t i, ‖f t i‖ ≤ 1) (hg : ∀ t j, ‖g t j‖ ≤ 1) :
    Bounded A B (fun i j => (∑ t ∈ I, c t * f t i * g t j) * K i j)
      ((∑ t ∈ I, ‖c t‖) * S) := by
  intro a b ha hb
  let term t i j := (a i * f t i) * (b j * g t j) * K i j
  have hterm (t : ι) : ‖∑ i ∈ A, ∑ j ∈ B, term t i j‖ ≤ S :=
    hK (fun i => a i * f t i) (fun j => b j * g t j)
      (fun i hi => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg _)).trans (by simpa using hf t i))
      (fun j hj => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hb j hj) (norm_nonneg _)).trans (by simpa using hg t j))
  have hsum : (∑ i ∈ A, ∑ j ∈ B, a i * b j * ((∑ t ∈ I, c t * f t i * g t j) * K i j)) =
      ∑ t ∈ I, c t * ∑ i ∈ A, ∑ j ∈ B, term t i j := by
    calc
      _ = ∑ i ∈ A, ∑ j ∈ B, ∑ t ∈ I, c t * term t i j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        dsimp only [term]
        ring
      _ = ∑ i ∈ A, ∑ t ∈ I, ∑ j ∈ B, c t * term t i j :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        simp only [mul_sum]
  rw [hsum, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun t _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hterm t) (norm_nonneg _))

theorem transport_equal {α β : Type*} (A : Finset α) (B : Finset β)
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S)
    {D : ℕ} [NeZero D] (r : α → ℕ) (s : β → ℕ)
    (hr : ∀ i, r i < D) (hs : ∀ j, s j < D) :
    Bounded A B (fun i j => (if r i = s j then 1 else 0) * K i j) S := by
  have h := transport_separated A B hK (univ : Finset (ZMod D)) (fun _ => (D : ℂ)⁻¹)
    (fun t i => ZMod.stdAddChar ((r i : ZMod D) * t))
    (fun t j => ZMod.stdAddChar (-(s j : ZMod D) * t))
    (fun _ _ => (Circle.norm_coe _).le) (fun _ _ => (Circle.norm_coe _).le)
  simp_rw [equality_fourier (hr _) (hs _), equality_fourier_cost, one_mul] at h
  exact h

/-- Padded comparison mask in the form used by the rectangle estimate. -/
theorem transport_less {α β : Type*} (A : Finset α) (B : Finset β)
    {K : α → β → ℂ} {S y : ℝ} (hK : Bounded A B K S) (hS : 0 ≤ S)
    {D : ℕ} [NeZero D] (hy : 1000000 ≤ y) (hD : D = ⌈y⌉₊)
    (r : α → ℕ) (s : β → ℕ) (hr : ∀ i, r i < D) (hs : ∀ j, s j < D) :
    Bounded A B (fun i j => (if r i < s j then 1 else 0) * K i j)
      ((1.02 + 0.32 * Real.log y) * S) := by
  have h := transport_separated A B hK (range (2 * D)) (fun t => coeff D (t : ZMod (2 * D)))
    (fun t i => ZMod.stdAddChar (((r i + 1 : ℕ) : ZMod (2 * D)) * (t : ZMod (2 * D))))
    (fun t j => ZMod.stdAddChar (-((s j : ZMod (2 * D)) * (t : ZMod (2 * D)))))
    (fun _ _ => (character_unit _).le) (fun _ _ => (character_unit _).le)
  simp_rw [inversion (hr _) (hs _)] at h
  intro a b ha hb
  exact (h a b ha hb).trans (mul_le_mul_of_nonneg_right (coefficient_sum_ceiling hy hD) hS)

end

end OppermannP2.ScoreTie
