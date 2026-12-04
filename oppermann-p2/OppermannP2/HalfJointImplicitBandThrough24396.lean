import OppermannP2.HalfJointImplicitBandThrough24380
import OppermannP2.HalfJointImplicitBandRow24380
import OppermannP2.HalfJointImplicitBandRow24384
import OppermannP2.HalfJointImplicitBandRow24388
import OppermannP2.HalfJointImplicitBandRow24392

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24396 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24396 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24380
  · exact implicit_through_24380 theta root tail ⟨row.1,earlier⟩
  by_cases before24384 : (n+1)^128 ≤ 2^24384
  · exact ImplicitJoint.CheckedBand.Row24380.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24384⟩
  by_cases before24388 : (n+1)^128 ≤ 2^24388
  · exact ImplicitJoint.CheckedBand.Row24384.certified theta root tail ⟨(lt_of_not_ge before24384).le,before24388⟩
  by_cases before24392 : (n+1)^128 ≤ 2^24392
  · exact ImplicitJoint.CheckedBand.Row24388.certified theta root tail ⟨(lt_of_not_ge before24388).le,before24392⟩
  exact ImplicitJoint.CheckedBand.Row24392.certified theta root tail ⟨(lt_of_not_ge before24392).le,row.2⟩

#print axioms implicit_through_24396

end OppermannP2.HalfJoint
