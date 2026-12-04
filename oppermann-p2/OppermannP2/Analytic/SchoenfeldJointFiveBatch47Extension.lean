import OppermannP2.Analytic.SchoenfeldJointFiveBatchExtension
import FiveSharedRange47To62

/-! Join four more shared terminal groups to the continuous initial range. -/

namespace OppermannP2.HalfJoint

set_option Elab.async false
set_option exponentiation.threshold 35000

theorem initial_through26992 {n : ℕ} (start : 2≤n)
    (past : (n+1)^128≤2^26992) : HoldsAt n := by
  by_cases early : (n+1)^128≤2^26736
  · exact initial_through26736 start early
  exact FiveSharedRange47To62.holdsAt ⟨(lt_of_not_ge early).le,past⟩

#print axioms initial_through26992

end OppermannP2.HalfJoint
