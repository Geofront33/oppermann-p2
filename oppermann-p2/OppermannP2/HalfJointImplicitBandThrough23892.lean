import OppermannP2.HalfJointImplicitBandThrough23740
import OppermannP2.HalfJointImplicitBandRow23740
import OppermannP2.HalfJointImplicitBandRow23780
import OppermannP2.HalfJointImplicitBandRow23820
import OppermannP2.HalfJointImplicitBandRow23856

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_23892 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 23892 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^23740
  · exact implicit_through_23740 theta root tail ⟨row.1,earlier⟩
  by_cases before23780 : (n+1)^128 ≤ 2^23780
  · exact ImplicitJoint.CheckedBand.Row23740.certified theta root tail ⟨(lt_of_not_ge earlier).le,before23780⟩
  by_cases before23820 : (n+1)^128 ≤ 2^23820
  · exact ImplicitJoint.CheckedBand.Row23780.certified theta root tail ⟨(lt_of_not_ge before23780).le,before23820⟩
  by_cases before23856 : (n+1)^128 ≤ 2^23856
  · exact ImplicitJoint.CheckedBand.Row23820.certified theta root tail ⟨(lt_of_not_ge before23820).le,before23856⟩
  exact ImplicitJoint.CheckedBand.Row23856.certified theta root tail ⟨(lt_of_not_ge before23856).le,row.2⟩

#print axioms implicit_through_23892

end OppermannP2.HalfJoint
