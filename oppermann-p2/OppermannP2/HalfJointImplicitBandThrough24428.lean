import OppermannP2.HalfJointImplicitBandThrough24412
import OppermannP2.HalfJointImplicitBandRow24412
import OppermannP2.HalfJointImplicitBandRow24416
import OppermannP2.HalfJointImplicitBandRow24420
import OppermannP2.HalfJointImplicitBandRow24424

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24428 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24428 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24412
  · exact implicit_through_24412 theta root tail ⟨row.1,earlier⟩
  by_cases before24416 : (n+1)^128 ≤ 2^24416
  · exact ImplicitJoint.CheckedBand.Row24412.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24416⟩
  by_cases before24420 : (n+1)^128 ≤ 2^24420
  · exact ImplicitJoint.CheckedBand.Row24416.certified theta root tail ⟨(lt_of_not_ge before24416).le,before24420⟩
  by_cases before24424 : (n+1)^128 ≤ 2^24424
  · exact ImplicitJoint.CheckedBand.Row24420.certified theta root tail ⟨(lt_of_not_ge before24420).le,before24424⟩
  exact ImplicitJoint.CheckedBand.Row24424.certified theta root tail ⟨(lt_of_not_ge before24424).le,row.2⟩

#print axioms implicit_through_24428

end OppermannP2.HalfJoint
