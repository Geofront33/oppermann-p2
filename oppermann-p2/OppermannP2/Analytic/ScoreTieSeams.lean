module

public import OppermannP2.Analytic.ScoreTieBeta
public import LegendreP2.Comparison

@[expose] public section

namespace OppermannP2.ScoreTie

open LegendreP2.Comparison Set
open scoped BigOperators

noncomputable section

/-- After prechecking the row inequality, the lower-score subtraction occurs
only in the strict-order branch of the first seam. -/
theorem firstSeam {a qScore uScore q u : ℕ} (hrow : a ≤ uScore)
    (horder : qScore < uScore → q < u) (weight : ℂ) :
    (if a ≤ qScore ∧ q ≤ u then (if q = u then weight else 1) else 0) =
      (if q < u then 1 else 0) + (if q = u then weight else 0) -
        (if qScore < a then 1 else 0) := by
  by_cases h : a ≤ qScore
  · rcases lt_trichotomy q u with hh | rfl | hh
    · simp [h, hh, hh.le, hh.ne, Nat.not_lt.mpr h]
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, hh.not_ge, hh.ne', hh.le, Nat.not_lt.mpr h]
  · have ha : qScore < a := Nat.lt_of_not_ge h
    have hl := horder (ha.trans_le hrow)
    simp [h, ha, hl, hl.ne]

/-- For two equality seams, the row uses its union count when their labels
coincide. Otherwise each seam has its own count and integration variable. -/
def jointRow (same : Prop) [Decidable same] (k₁ k₂ unionCount : ℕ) (t u : ℝ) : ℝ :=
  if same then rowFactor unionCount t else rowFactor k₁ t * rowFactor k₂ u

/-- The column independently detects coincident seam labels in its own word. -/
def jointCol (same : Prop) [Decidable same] (n₁ n₂ unionCount : ℕ) (t u : ℝ) : ℝ :=
  if same then colFactor unionCount t else colFactor n₁ t * colFactor n₂ u

theorem jointRow_mem_Icc (same : Prop) [Decidable same] (k₁ k₂ ku : ℕ)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    jointRow same k₁ k₂ ku t u ∈ Icc (0 : ℝ) 1 := by
  by_cases h : same
  · simpa [jointRow, h] using rowFactor_mem_Icc ku ht
  · have ha := rowFactor_mem_Icc k₁ ht
    have hb := rowFactor_mem_Icc k₂ hu
    rw [jointRow, ite_eq_right h]
    exact ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩

theorem jointCol_mem_Icc (same : Prop) [Decidable same] (n₁ n₂ nu : ℕ)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    jointCol same n₁ n₂ nu t u ∈ Icc (0 : ℝ) 1 := by
  by_cases h : same
  · simpa [jointCol, h] using colFactor_mem_Icc nu ht
  · have ha := colFactor_mem_Icc n₁ ht
    have hb := colFactor_mem_Icc n₂ hu
    rw [jointCol, ite_eq_right h]
    exact ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩

/-- When the two cross-axis equality tests hold, both local tests agree on
whether there is one shared bin or two. The integral uses its reciprocal
binomial coefficient exactly once in the former case. -/
theorem integral_jointRow_mul_jointCol
    {r₁ r₂ c₁ c₂ : ℕ} (h₁ : r₁ = c₁) (h₂ : r₂ = c₂)
    (k₁ k₂ ku n₁ n₂ nu : ℕ) :
    (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
      jointRow (r₁ = r₂) k₁ k₂ ku t u * jointCol (c₁ = c₂) n₁ n₂ nu t u) =
      if r₁ = r₂ then (Nat.choose ((ku + 1) + (nu + 1)) (ku + 1) : ℝ)⁻¹
      else (Nat.choose ((k₁ + 1) + (n₁ + 1)) (k₁ + 1) : ℝ)⁻¹ *
        (Nat.choose ((k₂ + 1) + (n₂ + 1)) (k₂ + 1) : ℝ)⁻¹ := by
  subst c₁
  subst c₂
  by_cases h : r₁ = r₂
  · simp [jointRow, jointCol, h, integral_rowFactor_mul_colFactor]
  · simp only [jointRow, jointCol, ite_eq_right h]
    simp_rw [show ∀ t u : ℝ,
      rowFactor k₁ t * rowFactor k₂ u * (colFactor n₁ t * colFactor n₂ u) =
      (rowFactor k₁ t * colFactor n₁ t) * (rowFactor k₂ u * colFactor n₂ u)
      from fun t u => by ring, intervalIntegral.integral_const_mul,
      integral_rowFactor_mul_colFactor, intervalIntegral.integral_mul_const,
      integral_rowFactor_mul_colFactor]

/-- A unit-interval mixture preserves a uniform bilinear bound. This allows
the beta factors to enter the rectangle estimate through its coefficient
hypotheses. -/
theorem transport_unit_integral {α β : Type*} (A : Finset α) (B : Finset β)
    {F : ℝ → α → β → ℂ} {S : ℝ}
    (hcont : ∀ i j, Continuous (fun t => F t i j))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, Bounded A B (F t) S) :
    Bounded A B (fun i j => ∫ t in (0 : ℝ)..1, F t i j) S := by
  intro a b ha hb
  let term (i : α) (j : β) (t : ℝ) := a i * b j * F t i j
  let total (t : ℝ) := ∑ i ∈ A, ∑ j ∈ B, term i j t
  have hterm (i : α) (j : β) : Continuous (term i j) :=
    continuous_const.mul (hcont i j)
  have hrow (i : α) : Continuous (fun t => ∑ j ∈ B, term i j t) :=
    continuous_finsetSum _ (fun j _ => hterm i j)
  have htotal : Continuous total := continuous_finsetSum _ (fun i _ => hrow i)
  have hsum : (∫ t in (0 : ℝ)..1, total t) =
      ∑ i ∈ A, ∑ j ∈ B, a i * b j * ∫ t in (0 : ℝ)..1, F t i j := by
    dsimp only [total]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hrow i).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hterm i j).intervalIntegrable _ _)]
    simp only [term, intervalIntegral.integral_const_mul]
  rw [← hsum]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one (htotal.norm.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
      (fun t ht => hbound t ht a b ha hb)).trans_eq (by simp)

end

end OppermannP2.ScoreTie
