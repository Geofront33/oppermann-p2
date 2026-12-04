import OppermannP2.HalfJointImplicitBandThrough24396
import OppermannP2.HalfJointImplicitBandRow24396
import OppermannP2.HalfJointImplicitBandRow24400
import OppermannP2.HalfJointImplicitBandRow24404
import OppermannP2.HalfJointImplicitBandRow24408

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24412 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24412 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24396
  · exact implicit_through_24396 theta root tail ⟨row.1,earlier⟩
  by_cases before24400 : (n+1)^128 ≤ 2^24400
  · exact ImplicitJoint.CheckedBand.Row24396.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24400⟩
  by_cases before24404 : (n+1)^128 ≤ 2^24404
  · exact ImplicitJoint.CheckedBand.Row24400.certified theta root tail ⟨(lt_of_not_ge before24400).le,before24404⟩
  by_cases before24408 : (n+1)^128 ≤ 2^24408
  · exact ImplicitJoint.CheckedBand.Row24404.certified theta root tail ⟨(lt_of_not_ge before24404).le,before24408⟩
  exact ImplicitJoint.CheckedBand.Row24408.certified theta root tail ⟨(lt_of_not_ge before24408).le,row.2⟩

#print axioms implicit_through_24412

end OppermannP2.HalfJoint
