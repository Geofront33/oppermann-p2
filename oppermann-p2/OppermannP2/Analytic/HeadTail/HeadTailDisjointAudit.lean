import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Prod

/-! For a reciprocal phase bound, keep the long-axis quadratic norm
until the mark and middle-parity projections have been added. A column
can belong to only the group encoded by its own factorization. -/

namespace OppermannP2.HeadTailDisjointAudit

open Finset Real

/-- Labelled projections charge each original coordinate at most once.
They need not cover the full support or contain every point of their label. -/
theorem labelled_sum_le {α ι : Type*} [DecidableEq ι] (groups : Finset ι)
    (support : Finset α) (cols : ι → Finset α) (label : α → ι) (f : α → ℝ)
    (f0 : ∀ x∈support, 0 ≤ f x)
    (member : ∀ g∈groups, ∀ x∈cols g, x∈support ∧ label x=g) :
    (∑ g∈groups, ∑ x∈cols g, f x) ≤ ∑ x∈support, f x := by
  calc
    _ ≤ ∑ g∈groups, ∑ x∈support.filter (fun x => label x=g), f x := by
      apply sum_le_sum
      intro g hg
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr (member g hg x hx))
        (fun x hx _ => f0 x (mem_filter.mp hx).1)
    _ = ∑ x∈support, ∑ g∈groups, if label x=g then f x else 0 := by
      simp_rw [sum_filter]
      rw [sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      by_cases h : label x∈groups
      · simp [eq_comm,h]
      · simpa [eq_comm,h] using f0 x hx

/-- Sum the long-axis square-root prices after assigning each column its
single mark/parity label. The scale can change with the box or fold. -/
theorem labelled_quadratic_norm {α ι : Type*} [DecidableEq ι] (groups : Finset ι)
    (support : Finset α) (cols : ι → Finset α) (label : α → ι) (f : α → ℝ) (w : ι → ℝ)
    {scale : ℝ} (scale0 : 0 ≤ scale) (f0 : ∀ x∈support, 0 ≤ f x)
    (member : ∀ g∈groups, ∀ x∈cols g, x∈support ∧ label x=g) :
    (∑ g∈groups, w g*sqrt (scale*∑ x∈cols g, f x)) ≤
      sqrt (∑ g∈groups, (w g)^2) * sqrt (scale*∑ x∈support, f x) := by
  have pos (g : ι) (hg : g∈groups) : 0 ≤ scale*∑ x∈cols g,f x :=
    mul_nonneg scale0 (sum_nonneg fun x hx=>f0 x (member g hg x hx).1)
  refine (sum_mul_le_sqrt_mul_sqrt groups w (fun g => sqrt (scale*∑ x∈cols g,f x))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply sqrt_le_sqrt
  have eq : (∑ g∈groups,sqrt (scale*∑ x∈cols g,f x)^2) = scale*(∑ g∈groups,∑ x∈cols g,f x) := by
    rw [mul_sum]
    exact sum_congr rfl (fun g hg => sq_sqrt (pos g hg))
  rw [eq]
  exact mul_le_mul_of_nonneg_left (labelled_sum_le groups support cols label f f0 member) scale0

/-- For two parities within each of the base and marked modes, the full
weight in the quadratic norm is below 1.644. -/
theorem marked_parity_constant : sqrt (2*((0.896:ℝ)^2+(0.74:ℝ)^2)) < 1.644 := by
  have h : sqrt (2*((0.896:ℝ)^2+(0.74:ℝ)^2)) ≤ 1.6435 :=
    (sqrt_le_left (by norm_num)).mpr (by norm_num)
  exact h.trans_lt (by norm_num)

def modeWeight (checked : Bool) : ℝ := if checked then 0.74 else 0.896

/-- Four disjoint long-column groups can share one reciprocal norm.
On a quotient after a fixed fold use the original label precomposed
with multiplication by its divisor. -/
theorem grouped_reciprocal_norm (support : Finset ℕ) (cols : Bool×Bool → Finset ℕ)
    (label : ℕ → Bool×Bool) {scale : ℝ} (scale0 : 0 ≤ scale)
    (member : ∀ g, ∀ x∈cols g, x∈support ∧ label x=g) :
    (∑ g : Bool×Bool, modeWeight g.1 * sqrt (scale*∑ x∈cols g,1/(x:ℝ)^2)) ≤
      1.644*sqrt (scale*∑ x∈support,1/(x:ℝ)^2) := by
  have core := labelled_quadratic_norm (univ : Finset (Bool×Bool)) support cols label
    (fun x => 1/(x:ℝ)^2) (fun g => modeWeight g.1) scale0
      (fun _ _ => by positivity) (fun g _ x hx=>member g x hx)
  have mass : (∑ g : Bool×Bool, modeWeight g.1^2)=2*((0.896:ℝ)^2+(0.74:ℝ)^2) := by
    rw [←univ_product_univ,sum_product]
    simp [modeWeight]
    ring
  rw [mass] at core
  exact core.trans (mul_le_mul_of_nonneg_right marked_parity_constant.le (sqrt_nonneg _))

#print axioms labelled_sum_le
#print axioms labelled_quadratic_norm
#print axioms grouped_reciprocal_norm

end OppermannP2.HeadTailDisjointAudit
