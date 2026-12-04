import OppermannP2.HalfJointImplicitBandThrough24440
import OppermannP2.HalfJointImplicitBandRow24440

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24448 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24448 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24440
  · exact implicit_through_24440 theta root tail ⟨row.1,earlier⟩
  exact ImplicitJoint.CheckedBand.Row24440.certified theta root tail ⟨(lt_of_not_ge earlier).le,row.2⟩

#print axioms implicit_through_24448

end OppermannP2.HalfJoint
