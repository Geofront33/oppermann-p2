import OppermannP2.HalfJointImplicitBandThrough24428
import OppermannP2.HalfJointImplicitBandRow24428
import OppermannP2.HalfJointImplicitBandRow24432
import OppermannP2.HalfJointImplicitBandRow24436

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24440 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24440 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24428
  · exact implicit_through_24428 theta root tail ⟨row.1,earlier⟩
  by_cases before24432 : (n+1)^128 ≤ 2^24432
  · exact ImplicitJoint.CheckedBand.Row24428.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24432⟩
  by_cases before24436 : (n+1)^128 ≤ 2^24436
  · exact ImplicitJoint.CheckedBand.Row24432.certified theta root tail ⟨(lt_of_not_ge before24432).le,before24436⟩
  exact ImplicitJoint.CheckedBand.Row24436.certified theta root tail ⟨(lt_of_not_ge before24436).le,row.2⟩

#print axioms implicit_through_24440

end OppermannP2.HalfJoint
