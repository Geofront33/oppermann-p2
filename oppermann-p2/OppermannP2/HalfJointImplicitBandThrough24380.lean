import OppermannP2.HalfJointImplicitBandThrough24348
import OppermannP2.HalfJointImplicitBandRow24348
import OppermannP2.HalfJointImplicitBandRow24356
import OppermannP2.HalfJointImplicitBandRow24364
import OppermannP2.HalfJointImplicitBandRow24372

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24380 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24380 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24348
  · exact implicit_through_24348 theta root tail ⟨row.1,earlier⟩
  by_cases before24356 : (n+1)^128 ≤ 2^24356
  · exact ImplicitJoint.CheckedBand.Row24348.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24356⟩
  by_cases before24364 : (n+1)^128 ≤ 2^24364
  · exact ImplicitJoint.CheckedBand.Row24356.certified theta root tail ⟨(lt_of_not_ge before24356).le,before24364⟩
  by_cases before24372 : (n+1)^128 ≤ 2^24372
  · exact ImplicitJoint.CheckedBand.Row24364.certified theta root tail ⟨(lt_of_not_ge before24364).le,before24372⟩
  exact ImplicitJoint.CheckedBand.Row24372.certified theta root tail ⟨(lt_of_not_ge before24372).le,row.2⟩

#print axioms implicit_through_24380

end OppermannP2.HalfJoint
