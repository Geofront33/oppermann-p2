import OppermannP2.HalfJointRefinedThrough22636
import OppermannP2.HalfJointImplicitBandRow22636
import OppermannP2.HalfJointImplicitBandRow22700
import OppermannP2.HalfJointImplicitBandRow22764
import OppermannP2.HalfJointImplicitBandRow22828
import OppermannP2.HalfJointImplicitBandRow22892
import OppermannP2.HalfJointImplicitBandRow22956
import OppermannP2.HalfJointImplicitBandRow23020

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_23076 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 23076 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^22636
  · exact refined_through_22636 theta root ⟨row.1,earlier⟩
  by_cases before22700 : (n+1)^128 ≤ 2^22700
  · exact ImplicitJoint.CheckedBand.Row22636.certified theta root tail ⟨(lt_of_not_ge earlier).le,before22700⟩
  by_cases before22764 : (n+1)^128 ≤ 2^22764
  · exact ImplicitJoint.CheckedBand.Row22700.certified theta root tail ⟨(lt_of_not_ge before22700).le,before22764⟩
  by_cases before22828 : (n+1)^128 ≤ 2^22828
  · exact ImplicitJoint.CheckedBand.Row22764.certified theta root tail ⟨(lt_of_not_ge before22764).le,before22828⟩
  by_cases before22892 : (n+1)^128 ≤ 2^22892
  · exact ImplicitJoint.CheckedBand.Row22828.certified theta root tail ⟨(lt_of_not_ge before22828).le,before22892⟩
  by_cases before22956 : (n+1)^128 ≤ 2^22956
  · exact ImplicitJoint.CheckedBand.Row22892.certified theta root tail ⟨(lt_of_not_ge before22892).le,before22956⟩
  by_cases before23020 : (n+1)^128 ≤ 2^23020
  · exact ImplicitJoint.CheckedBand.Row22956.certified theta root tail ⟨(lt_of_not_ge before22956).le,before23020⟩
  exact ImplicitJoint.CheckedBand.Row23020.certified theta root tail ⟨(lt_of_not_ge before23020).le,row.2⟩

#print axioms implicit_through_23076

end OppermannP2.HalfJoint
