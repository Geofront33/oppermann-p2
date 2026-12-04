import OppermannP2.HalfJointImplicitBandThrough23552
import OppermannP2.HalfJointImplicitBandRow23552
import OppermannP2.HalfJointImplicitBandRow23604
import OppermannP2.HalfJointImplicitBandRow23652
import OppermannP2.HalfJointImplicitBandRow23696

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_23740 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 23740 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^23552
  · exact implicit_through_23552 theta root tail ⟨row.1,earlier⟩
  by_cases before23604 : (n+1)^128 ≤ 2^23604
  · exact ImplicitJoint.CheckedBand.Row23552.certified theta root tail ⟨(lt_of_not_ge earlier).le,before23604⟩
  by_cases before23652 : (n+1)^128 ≤ 2^23652
  · exact ImplicitJoint.CheckedBand.Row23604.certified theta root tail ⟨(lt_of_not_ge before23604).le,before23652⟩
  by_cases before23696 : (n+1)^128 ≤ 2^23696
  · exact ImplicitJoint.CheckedBand.Row23652.certified theta root tail ⟨(lt_of_not_ge before23652).le,before23696⟩
  exact ImplicitJoint.CheckedBand.Row23696.certified theta root tail ⟨(lt_of_not_ge before23696).le,row.2⟩

#print axioms implicit_through_23740

end OppermannP2.HalfJoint
