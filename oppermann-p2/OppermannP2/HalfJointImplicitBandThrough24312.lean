import OppermannP2.HalfJointImplicitBandThrough24264
import OppermannP2.HalfJointImplicitBandRow24264
import OppermannP2.HalfJointImplicitBandRow24276
import OppermannP2.HalfJointImplicitBandRow24288
import OppermannP2.HalfJointImplicitBandRow24300

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24312 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24312 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24264
  · exact implicit_through_24264 theta root tail ⟨row.1,earlier⟩
  by_cases before24276 : (n+1)^128 ≤ 2^24276
  · exact ImplicitJoint.CheckedBand.Row24264.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24276⟩
  by_cases before24288 : (n+1)^128 ≤ 2^24288
  · exact ImplicitJoint.CheckedBand.Row24276.certified theta root tail ⟨(lt_of_not_ge before24276).le,before24288⟩
  by_cases before24300 : (n+1)^128 ≤ 2^24300
  · exact ImplicitJoint.CheckedBand.Row24288.certified theta root tail ⟨(lt_of_not_ge before24288).le,before24300⟩
  exact ImplicitJoint.CheckedBand.Row24300.certified theta root tail ⟨(lt_of_not_ge before24300).le,row.2⟩

#print axioms implicit_through_24312

end OppermannP2.HalfJoint
