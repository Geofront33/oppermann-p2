import OppermannP2.Analytic.HeadTail.HeadTailVerified
import SpacedInitialCounts
import SpacedSixVerified

namespace OppermannP2

set_option exponentiation.threshold 45000

/-- Each open Oppermann half interval contains a prime or the product of two distinct primes. -/
theorem oppermann_p2 : Target := by
  intro n start
  by_cases initial : n^2+2*n < 2^78
  · have upper : (n+1)^2 ≤ 2^78 := calc
      (n+1)^2 = n^2+2*n+1 := by ring
      _ ≤ 2^78 := Nat.succ_le_of_lt initial
    have score := Nat.pow_le_pow_left upper 64
    rw [←pow_mul, ←pow_mul] at score
    exact SpacedSixBudgets.holds_of_count start
      (HalfTerminalFive.counts_before_transition start score)
  by_cases finite : n^2+2*n < 2^489
  · exact spacedSix_holdsAt (le_of_not_gt initial) finite
  have score := Nat.pow_le_pow_left (le_of_not_gt finite) 4
  rw [←pow_mul] at score
  exact HeadTailVerified.holdsAt score

#print axioms oppermann_p2

end OppermannP2
