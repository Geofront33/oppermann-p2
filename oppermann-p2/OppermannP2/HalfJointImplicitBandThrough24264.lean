import OppermannP2.HalfJointImplicitBandThrough24200
import OppermannP2.HalfJointImplicitBandRow24200
import OppermannP2.HalfJointImplicitBandRow24216
import OppermannP2.HalfJointImplicitBandRow24232
import OppermannP2.HalfJointImplicitBandRow24248

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24264 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24264 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24200
  · exact implicit_through_24200 theta root tail ⟨row.1,earlier⟩
  by_cases before24216 : (n+1)^128 ≤ 2^24216
  · exact ImplicitJoint.CheckedBand.Row24200.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24216⟩
  by_cases before24232 : (n+1)^128 ≤ 2^24232
  · exact ImplicitJoint.CheckedBand.Row24216.certified theta root tail ⟨(lt_of_not_ge before24216).le,before24232⟩
  by_cases before24248 : (n+1)^128 ≤ 2^24248
  · exact ImplicitJoint.CheckedBand.Row24232.certified theta root tail ⟨(lt_of_not_ge before24232).le,before24248⟩
  exact ImplicitJoint.CheckedBand.Row24248.certified theta root tail ⟨(lt_of_not_ge before24248).le,row.2⟩

#print axioms implicit_through_24264

end OppermannP2.HalfJoint
