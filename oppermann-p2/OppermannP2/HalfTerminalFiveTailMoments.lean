import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Bound the same weighted tail for several row-dependent shifts. -/

namespace OppermannP2.HalfTerminalFive

open Finset

private theorem inverse_shift_le {x d : ℝ} (positive : 0 < x) (shift : 0 ≤ d) :
    1/(x+d) ≤ 1/x-d/x^2+d^2/x^3-d^3/x^4+d^4/x^5-d^5/x^6+d^6/x^7-d^7/x^8+d^8/x^9 := by
  have denom : 0 < x+d := by positivity
  have expansion : 1/(x+d)+d^9/(x^9*(x+d)) =
      1/x-d/x^2+d^2/x^3-d^3/x^4+d^4/x^5-d^5/x^6+d^6/x^7-d^7/x^8+d^8/x^9 := by
    field_simp
    ring
  linarith only [expansion, show 0≤d^9/(x^9*(x+d)) by positivity]

noncomputable def tailMoment (S : Finset ℕ) (x c : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ a ∈ S, c a/(x a)^(r+1)

theorem shifted_tail_le_moments (S : Finset ℕ) (x c : ℕ → ℝ) {d : ℝ}
    (positive : ∀ a∈S, 0 < x a) (weight : ∀ a∈S, 0 ≤ c a) (shift : 0 ≤ d) :
    (∑ a∈S, c a/(x a+d)) ≤
      tailMoment S x c 0 - d*tailMoment S x c 1 + d^2*tailMoment S x c 2 -
      d^3*tailMoment S x c 3 + d^4*tailMoment S x c 4 - d^5*tailMoment S x c 5 +
      d^6*tailMoment S x c 6 - d^7*tailMoment S x c 7 + d^8*tailMoment S x c 8 := by
  unfold tailMoment
  simp only [Nat.reduceAdd, pow_one]
  simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro a selected
  have h := mul_le_mul_of_nonneg_left (inverse_shift_le (positive a selected) shift) (weight a selected)
  convert h using 1 <;> ring

#print axioms shifted_tail_le_moments

end OppermannP2.HalfTerminalFive
