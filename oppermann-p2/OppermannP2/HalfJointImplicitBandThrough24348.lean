import OppermannP2.HalfJointImplicitBandThrough24312
import OppermannP2.HalfJointImplicitBandRow24312
import OppermannP2.HalfJointImplicitBandRow24324
import OppermannP2.HalfJointImplicitBandRow24332
import OppermannP2.HalfJointImplicitBandRow24340

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24348 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24348 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24312
  · exact implicit_through_24312 theta root tail ⟨row.1,earlier⟩
  by_cases before24324 : (n+1)^128 ≤ 2^24324
  · exact ImplicitJoint.CheckedBand.Row24312.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24324⟩
  by_cases before24332 : (n+1)^128 ≤ 2^24332
  · exact ImplicitJoint.CheckedBand.Row24324.certified theta root tail ⟨(lt_of_not_ge before24324).le,before24332⟩
  by_cases before24340 : (n+1)^128 ≤ 2^24340
  · exact ImplicitJoint.CheckedBand.Row24332.certified theta root tail ⟨(lt_of_not_ge before24332).le,before24340⟩
  exact ImplicitJoint.CheckedBand.Row24340.certified theta root tail ⟨(lt_of_not_ge before24340).le,row.2⟩

#print axioms implicit_through_24348

end OppermannP2.HalfJoint
