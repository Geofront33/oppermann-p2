import OppermannP2.Analytic.SchoenfeldJointRefinedClosed
import OppermannP2.Analytic.SchoenfeldJointImplicitClosed

/-! Join the verified finite sieve and its two joint ranges. -/

namespace OppermannP2.HalfJoint

set_option exponentiation.threshold 27000
set_option maxRecDepth 30000

theorem initial_through26416 {n : ℕ} (start : 2 ≤ n)
    (endScore : (n+1)^128 ≤ 2^26416) : HoldsAt n := by
  by_cases early : (n+1)^128 ≤ 2^22636
  · exact initial_through22636 start early
  exact ImplicitJoint.implicit_22636_through_26416 ⟨(lt_of_not_ge early).le,endScore⟩

#print axioms initial_through26416

end OppermannP2.HalfJoint
