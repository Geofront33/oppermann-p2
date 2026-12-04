import OppermannP2.Analytic.ButheCertificate.Block051

namespace OppermannP2.ExplicitChebyshevButhe

open Real Chebyshev

/-- Exact direct computation of the lower signed Büthe estimate through (10^7). -/
theorem lower_sign_direct {x : ℝ} (lo : 1 ≤ x) (hi : x ≤ 10000000) :
    0.05 * sqrt x < x - theta x := by
  apply through_151.2.1 x lo
  exact hi.trans_lt (by norm_num)

/-- Exact direct computation of the upper signed Büthe estimate through (10^7). -/
theorem upper_sqrt_direct {x : ℝ} (lo : 1427 ≤ x) (hi : x ≤ 10000000) :
    x - theta x ≤ 1.95 * sqrt x := by
  apply through_151.2.2 x lo
  exact hi.trans_lt (by norm_num)

/-- The absolute square-root error with the smaller cutoff used by the quartic proof. -/
theorem sqrt_error_direct {x : ℝ} (lo : 1423 ≤ x) (hi : x ≤ 10000000) :
    |theta x - x| ≤ 2 * sqrt x := by
  have below := lower_sign_direct (by linarith only [lo]) hi
  have sign : theta x - x ≤ 0 := by linarith only [below, sqrt_nonneg x]
  rw [abs_of_nonpos sign, neg_sub]
  rcases lt_or_ge x 1427 with early | late
  · exact short_sqrt_upper lo early
  · exact (upper_sqrt_direct late hi).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg x))

#print axioms lower_sign_direct
#print axioms upper_sqrt_direct
#print axioms sqrt_error_direct

end OppermannP2.ExplicitChebyshevButhe
