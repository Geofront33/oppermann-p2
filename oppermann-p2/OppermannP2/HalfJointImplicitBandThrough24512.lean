import OppermannP2.HalfJointImplicitBandThrough24448
import OppermannP2.HalfJointImplicitBandRow24448
import OppermannP2.HalfJointImplicitBandRow24496

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24512 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24512 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24448
  · exact implicit_through_24448 theta root tail ⟨row.1,earlier⟩
  by_cases before24496 : (n+1)^128 ≤ 2^24496
  · exact ImplicitJoint.CheckedBand.Row24448.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24496⟩
  exact ImplicitJoint.CheckedBand.Row24496.certified theta root tail ⟨(lt_of_not_ge before24496).le,row.2⟩

#print axioms implicit_through_24512

end OppermannP2.HalfJoint
