import OppermannP2.Analytic.SchoenfeldJointInitialClosed
import OppermannP2.HalfJointImplicitCenteredRow26576
import OppermannP2.HalfJointImplicitCenteredRow26584

/-! Continue the initial segment with the centered joint-sieve bank. -/

namespace OppermannP2.HalfJoint

set_option exponentiation.threshold 27000

theorem initial_through26584 {n : ℕ} (start : 2 ≤ n)
    (endScore : (n+1)^128 ≤ 2^26584) : HoldsAt n := by
  by_cases early : (n+1)^128 ≤ 2^26416
  · exact initial_through26416 start early
  exact ImplicitJoint.centered_26416_through_26584 ⟨(lt_of_not_ge early).le,endScore⟩

#print axioms initial_through26584

theorem initial_through26600 {n : ℕ} (start : 2 ≤ n)
    (endScore : (n+1)^128 ≤ 2^26600) : HoldsAt n := by
  by_cases early : (n+1)^128 ≤ 2^26584
  · exact initial_through26584 start early
  exact ImplicitJoint.centered_26584_through_26600 ⟨(lt_of_not_ge early).le,endScore⟩

#print axioms initial_through26600

end OppermannP2.HalfJoint
