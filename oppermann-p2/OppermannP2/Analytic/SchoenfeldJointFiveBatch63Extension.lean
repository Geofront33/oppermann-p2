import OppermannP2.Analytic.SchoenfeldJointFiveBatch47Extension
import FiveSharedRange63To86

/-! Extend the initial range by the four six-row groups. -/

namespace OppermannP2.HalfJoint

set_option Elab.async false
set_option exponentiation.threshold 35000

theorem initial_through27376 {n : ℕ} (start : 2≤n)
    (past : (n+1)^128≤2^27376) : HoldsAt n := by
  by_cases early : (n+1)^128≤2^26992
  · exact initial_through26992 start early
  exact FiveSharedRange63To86.holdsAt ⟨(lt_of_not_ge early).le,past⟩

#print axioms initial_through27376

end OppermannP2.HalfJoint
