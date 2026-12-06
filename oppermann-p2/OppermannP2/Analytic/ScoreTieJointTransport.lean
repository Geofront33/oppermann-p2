module

public import OppermannP2.Analytic.ScoreTieMaskTransport
public import OppermannP2.Analytic.ScoreTieSeams

@[expose] public section

namespace OppermannP2.ScoreTie

open LegendreP2.Comparison Set

noncomputable section

private theorem transport_joint_integral {α β : Type*} (A : Finset α) (B : Finset β)
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S)
    (r₁ r₂ : α → ℕ) (c₁ c₂ : β → ℕ)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) :
    Bounded A B (fun i j => ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
      ((jointRow (r₁ i = r₂ i) (k₁ i) (k₂ i) (ku i) t u : ℝ) : ℂ) *
      (jointCol (c₁ j = c₂ j) (n₁ j) (n₂ j) (nu j) t u : ℝ) * K i j) S := by
  let F (t u : ℝ) (i : α) (j : β) :=
    ((jointRow (r₁ i = r₂ i) (k₁ i) (k₂ i) (ku i) t u : ℝ) : ℂ) *
      (jointCol (c₁ j = c₂ j) (n₁ j) (n₂ j) (nu j) t u : ℝ) * K i j
  change Bounded A B (fun i j => ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, F t u i j) S
  apply transport_unit_integral A B
  · intro i j
    let a (t : ℝ) := rowFactor (if r₁ i = r₂ i then ku i else k₁ i) t *
      colFactor (if c₁ j = c₂ j then nu j else n₁ j) t
    let b (u : ℝ) := ((if r₁ i = r₂ i then 1 else rowFactor (k₂ i) u) *
      (if c₁ j = c₂ j then 1 else colFactor (n₂ j) u) : ℝ)
    have hshape (t u : ℝ) : F t u i j = (a t : ℂ) * ((b u : ℂ) * K i j) := by
      by_cases hr : r₁ i = r₂ i <;> by_cases hc : c₁ j = c₂ j <;>
        simp [F, a, b, jointRow, jointCol, hr, hc] <;> ring
    simp_rw [hshape, intervalIntegral.integral_const_mul]
    exact Complex.continuous_ofReal.comp
      ((continuous_rowFactor _).mul (continuous_colFactor _)) |>.mul continuous_const
  · intro t ht
    apply transport_unit_integral A B
    · intro i j
      by_cases hr : r₁ i = r₂ i <;> by_cases hc : c₁ j = c₂ j <;>
        simp [F, jointRow, jointCol, hr, hc, rowFactor, colFactor] <;> fun_prop
    · intro u hu
      let f := Formula.atom
        (fun i => (jointRow (r₁ i = r₂ i) (k₁ i) (k₂ i) (ku i) t u : ℂ))
        (fun j => (jointCol (c₁ j = c₂ j) (n₁ j) (n₂ j) (nu j) t u : ℂ))
        (fun i => by
          have hb := jointRow_mem_Icc (r₁ i = r₂ i) (k₁ i) (k₂ i) (ku i) ht hu
          rw [Complex.norm_real, Real.norm_of_nonneg hb.1]
          exact hb.2)
        (fun j => by
          have hb := jointCol_mem_Icc (c₁ j = c₂ j) (n₁ j) (n₂ j) (nu j) ht hu
          rw [Complex.norm_real, Real.norm_of_nonneg hb.1]
          exact hb.2)
      simpa only [F, f, Formula.value, Formula.cost, one_mul] using f.transport A B hK

/-- The two gated seam equalities and their jointly normalized bin weights
transport a rectangle estimate at cost one. -/
theorem transport_joint_equalities {α β : Type*} (A : Finset α) (B : Finset β)
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S)
    {D : ℕ} [NeZero D] (r₁ r₂ : α → ℕ) (c₁ c₂ : β → ℕ)
    (hr₁ : ∀ i, r₁ i < D) (hr₂ : ∀ i, r₂ i < D)
    (hc₁ : ∀ j, c₁ j < D) (hc₂ : ∀ j, c₂ j < D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) :
    Bounded A B (fun i j =>
      (if r₁ i = c₁ j ∧ r₂ i = c₂ j then
        (if r₁ i = r₂ i then
          (Nat.choose ((ku i + 1) + (nu j + 1)) (ku i + 1) : ℝ)⁻¹
        else
          (Nat.choose ((k₁ i + 1) + (n₁ j + 1)) (k₁ i + 1) : ℝ)⁻¹ *
          (Nat.choose ((k₂ i + 1) + (n₂ j + 1)) (k₂ i + 1) : ℝ)⁻¹)
      else 0 : ℝ) * K i j) S := by
  have h := transport_equal A B
    (transport_equal A B
      (transport_joint_integral A B hK r₁ r₂ c₁ c₂ k₁ k₂ ku n₁ n₂ nu)
      r₂ c₂ hr₂ hc₂)
    r₁ c₁ hr₁ hc₁
  intro a b ha hb
  convert h a b ha hb using 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  by_cases h₁ : r₁ i = c₁ j <;> by_cases h₂ : r₂ i = c₂ j <;> simp [h₁, h₂]
  left
  simp_rw [← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  rw [integral_jointRow_mul_jointCol rfl rfl]

end

end OppermannP2.ScoreTie
