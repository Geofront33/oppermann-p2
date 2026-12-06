import OppermannP2.Analytic.HeadTail.HeadTailVerified
import OppermannP2.InitialWideFrontier
import SpacedSixVerified

namespace OppermannP2

set_option exponentiation.threshold 45000

/-- The existence theorem using direct witnesses throughout the initial range.
The shared finite sieve and D9 bridge then lead to the uniform high-window count. -/
theorem oppermann_p2_four_regimes : Target := by
  intro n start
  by_cases initial : n ^ 2 + 2 * n < 2 ^ 78
  · have square : (n + 1) ^ 2 ≤ (2 : ℕ) ^ 78 := calc
      (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      _ ≤ 2 ^ 78 := Nat.succ_le_of_lt initial
    have bounded : n + 1 ≤ (2 : ℕ) ^ 39 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      simpa only [← pow_mul] using square
    have within : n ≤ 549755813888 := by
      norm_num at bounded
      omega
    exact InitialCertificate.through549755813888 start within
  by_cases finite : n ^ 2 + 2 * n < 2 ^ 489
  · exact spacedSix_holdsAt (le_of_not_gt initial) finite
  have score := Nat.pow_le_pow_left (le_of_not_gt finite) 4
  rw [← pow_mul] at score
  exact HeadTailVerified.holdsAt score

#print axioms oppermann_p2_four_regimes

end OppermannP2
