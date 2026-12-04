import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.Verified
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.Verified

namespace OppermannP2.AdaptiveD9Separated2293Through2325

theorem verified {n : ℕ} (lo : 2^2293 ≤ (n^2+2*n)^4)
    (hi : (n^2+2*n)^4 < 2^2325) : HoldsAt n := by
  by_cases before2309 : (n^2+2*n)^4 < 2^2309
  · exact OppermannP2.AdaptiveD9SeparatedMark2293Through2309.verified lo before2309
  exact OppermannP2.AdaptiveD9SeparatedMark2309Through2325.verified (le_of_not_gt before2309) hi

def intervalStart : ℕ := 191744319729521386533742683410618855052250334419808316564904639894177349867271690925151
def intervalStop : ℕ := 3067909115672342184539882934569901680836005350716933065038474238306837597876347054802417

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : intervalStart ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (order : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left order 2) (Nat.mul_le_mul_left 2 order)) 4
  have first : 2^2293 ≤ (intervalStart^2+2*intervalStart)^4 := by decide +kernel
  have last : ((intervalStop-1)^2+2*(intervalStop-1))^4 < 2^2325 := by decide +kernel
  have before : n ≤ intervalStop-1 := by omega
  exact verified (first.trans (monotone lo)) ((monotone before).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9Separated2293Through2325
