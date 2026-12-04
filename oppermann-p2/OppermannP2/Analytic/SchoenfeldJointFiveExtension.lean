import OppermannP2.Analytic.SchoenfeldJointExtended
import FiveObservedRow38

/-! Close the small overlap between the centered joint sieve and the
first newly checked five-column row. -/

namespace OppermannP2.HalfJoint

set_option Elab.async false
set_option exponentiation.threshold 35000

theorem initial_through26608 {n : ℕ} (start : 2 ≤ n)
    (past : (n+1)^128 ≤ 2^26608) : HoldsAt n := by
  by_cases early : (n+1)^128 ≤ 2^26600
  · exact initial_through26600 start early
  have before : (2:ℕ)^26592 ≤ 2^26600 := Nat.pow_le_pow_right (by decide) (by decide)
  exact FiveObservedRow38.holdsAt ⟨before.trans (lt_of_not_ge early).le,past⟩

#print axioms initial_through26608

end OppermannP2.HalfJoint
