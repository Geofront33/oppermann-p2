import OppermannP2.HalfJointImplicitBandThrough23892
import OppermannP2.HalfJointImplicitBandRow23892
import OppermannP2.HalfJointImplicitBandRow23928
import OppermannP2.HalfJointImplicitBandRow23960
import OppermannP2.HalfJointImplicitBandRow23992

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24020 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24020 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^23892
  · exact implicit_through_23892 theta root tail ⟨row.1,earlier⟩
  by_cases before23928 : (n+1)^128 ≤ 2^23928
  · exact ImplicitJoint.CheckedBand.Row23892.certified theta root tail ⟨(lt_of_not_ge earlier).le,before23928⟩
  by_cases before23960 : (n+1)^128 ≤ 2^23960
  · exact ImplicitJoint.CheckedBand.Row23928.certified theta root tail ⟨(lt_of_not_ge before23928).le,before23960⟩
  by_cases before23992 : (n+1)^128 ≤ 2^23992
  · exact ImplicitJoint.CheckedBand.Row23960.certified theta root tail ⟨(lt_of_not_ge before23960).le,before23992⟩
  exact ImplicitJoint.CheckedBand.Row23992.certified theta root tail ⟨(lt_of_not_ge before23992).le,row.2⟩

#print axioms implicit_through_24020

end OppermannP2.HalfJoint
