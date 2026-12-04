import OppermannP2.Analytic.SchoenfeldJointFiveBatch63Extension
import FiveSharedRows87To145

/-! Finish the width-sixteen rows and meet the common width-four proof. -/

namespace OppermannP2.HalfJoint

set_option exponentiation.threshold 35000

theorem initial_through28320 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^28320) : HoldsAt n := by
  by_cases early : (n+1)^128 ≤ 2^27376
  · exact initial_through27376 start early
  exact FiveSharedRows87To145.holdsAt ⟨(lt_of_not_ge early).le,stop⟩

#print axioms initial_through28320

end OppermannP2.HalfJoint
