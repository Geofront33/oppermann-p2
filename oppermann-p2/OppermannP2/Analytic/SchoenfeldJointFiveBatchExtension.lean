import OppermannP2.Analytic.SchoenfeldJointFiveFourExtension
import FiveSharedRows43To46

/-! Join the next shared five-column batch to the continuous initial range. -/

namespace OppermannP2.HalfJoint

set_option Elab.async false
set_option exponentiation.threshold 35000

theorem initial_through26736 {n : ℕ} (start : 2≤n)
    (past : (n+1)^128≤2^26736) : HoldsAt n := by
  by_cases early : (n+1)^128≤2^26672
  · exact initial_through26672 start early
  exact FiveSharedRows43To46.holdsAt ⟨(lt_of_not_ge early).le,past⟩

#print axioms initial_through26736

end OppermannP2.HalfJoint
