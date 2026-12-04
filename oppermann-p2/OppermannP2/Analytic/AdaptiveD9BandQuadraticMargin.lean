import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common lower-margin check for the interior of a D9 parity axis. -/

namespace OppermannP2.AdaptiveD9BandQuadraticMargin

def margin (quadratic linear constant t : ℝ) : ℝ :=
  quadratic * t^2 + linear * t + constant

/-- The chord can exceed the quadratic by at most its curvature coefficient
times the square of half the interval length. -/
theorem of_endpoints {a b c left right target t : ℝ}
    (curvature : 0 ≤ a) (length : left < right)
    (lower : left ≤ t) (upper : t ≤ right)
    (first : target + a*((right-left)/2)^2 ≤ margin a b c left)
    (last : target + a*((right-left)/2)^2 ≤ margin a b c right) :
    target ≤ margin a b c t := by
  have chord : (right-left)*(target+a*((right-left)/2)^2) ≤
      (right-t)*margin a b c left+(t-left)*margin a b c right := by
    have x := mul_le_mul_of_nonneg_left first (sub_nonneg.mpr upper)
    have y := mul_le_mul_of_nonneg_left last (sub_nonneg.mpr lower)
    nlinarith only [x,y]
  have shape : (right-t)*margin a b c left+(t-left)*margin a b c right =
      (right-left)*(margin a b c t+a*((t-left)*(right-t))) := by
    unfold margin
    ring
  rw [shape] at chord
  have excess : a*((t-left)*(right-t)) ≤ a*((right-left)/2)^2 := by
    apply mul_le_mul_of_nonneg_left _ curvature
    nlinarith only [sq_nonneg (t-(left+right)/2)]
  by_contra! reversed
  have strict := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le reversed excess) (sub_pos.mpr length)
  exact (not_lt_of_ge chord) strict

theorem lower_from_left {a b c left t : ℝ} (curvature : 0 ≤ a) (inside : left ≤ t)
    (slope : 0 ≤ 2*a*left+b) : margin a b c left ≤ margin a b c t := by
  have nonnegative : 0 ≤ (t-left)*(a*(t-left)+(2*a*left+b)) :=
    mul_nonneg (sub_nonneg.mpr inside) (add_nonneg (mul_nonneg curvature (sub_nonneg.mpr inside)) slope)
  have shape : margin a b c t-margin a b c left =
      (t-left)*(a*(t-left)+(2*a*left+b)) := by
    unfold margin
    ring
  exact sub_nonneg.mp (shape.symm ▸ nonnegative)

theorem lower_from_right {a b c right t : ℝ} (curvature : 0 ≤ a) (inside : t ≤ right)
    (slope : 2*a*right+b ≤ 0) : margin a b c right ≤ margin a b c t := by
  have nonnegative : 0 ≤ (right-t)*(a*(right-t)-(2*a*right+b)) :=
    mul_nonneg (sub_nonneg.mpr inside) (sub_nonneg.mpr
      (slope.trans (mul_nonneg curvature (sub_nonneg.mpr inside))))
  have shape : margin a b c t-margin a b c right =
      (right-t)*(a*(right-t)-(2*a*right+b)) := by
    unfold margin
    ring
  exact sub_nonneg.mp (shape.symm ▸ nonnegative)

#print axioms of_endpoints
#print axioms lower_from_left
#print axioms lower_from_right

end OppermannP2.AdaptiveD9BandQuadraticMargin
