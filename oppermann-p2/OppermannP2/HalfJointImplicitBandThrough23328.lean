import OppermannP2.HalfJointImplicitBandThrough23076
import OppermannP2.HalfJointImplicitBandRow23076
import OppermannP2.HalfJointImplicitBandRow23140
import OppermannP2.HalfJointImplicitBandRow23204
import OppermannP2.HalfJointImplicitBandRow23268

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_23328 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 23328 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^23076
  · exact implicit_through_23076 theta root tail ⟨row.1,earlier⟩
  by_cases before23140 : (n+1)^128 ≤ 2^23140
  · exact ImplicitJoint.CheckedBand.Row23076.certified theta root tail ⟨(lt_of_not_ge earlier).le,before23140⟩
  by_cases before23204 : (n+1)^128 ≤ 2^23204
  · exact ImplicitJoint.CheckedBand.Row23140.certified theta root tail ⟨(lt_of_not_ge before23140).le,before23204⟩
  by_cases before23268 : (n+1)^128 ≤ 2^23268
  · exact ImplicitJoint.CheckedBand.Row23204.certified theta root tail ⟨(lt_of_not_ge before23204).le,before23268⟩
  exact ImplicitJoint.CheckedBand.Row23268.certified theta root tail ⟨(lt_of_not_ge before23268).le,row.2⟩

#print axioms implicit_through_23328

end OppermannP2.HalfJoint
