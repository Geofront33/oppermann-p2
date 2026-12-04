import OppermannP2.HalfJointImplicitBandThrough24120
import OppermannP2.HalfJointImplicitBandRow24120
import OppermannP2.HalfJointImplicitBandRow24140
import OppermannP2.HalfJointImplicitBandRow24160
import OppermannP2.HalfJointImplicitBandRow24180

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24200 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24200 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24120
  · exact implicit_through_24120 theta root tail ⟨row.1,earlier⟩
  by_cases before24140 : (n+1)^128 ≤ 2^24140
  · exact ImplicitJoint.CheckedBand.Row24120.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24140⟩
  by_cases before24160 : (n+1)^128 ≤ 2^24160
  · exact ImplicitJoint.CheckedBand.Row24140.certified theta root tail ⟨(lt_of_not_ge before24140).le,before24160⟩
  by_cases before24180 : (n+1)^128 ≤ 2^24180
  · exact ImplicitJoint.CheckedBand.Row24160.certified theta root tail ⟨(lt_of_not_ge before24160).le,before24180⟩
  exact ImplicitJoint.CheckedBand.Row24180.certified theta root tail ⟨(lt_of_not_ge before24180).le,row.2⟩

#print axioms implicit_through_24200

end OppermannP2.HalfJoint
