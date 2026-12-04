import OppermannP2.HalfJointImplicitBandThrough23328
import OppermannP2.HalfJointImplicitBandRow23328
import OppermannP2.HalfJointImplicitBandRow23388
import OppermannP2.HalfJointImplicitBandRow23444
import OppermannP2.HalfJointImplicitBandRow23500

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_23552 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 23552 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^23328
  · exact implicit_through_23328 theta root tail ⟨row.1,earlier⟩
  by_cases before23388 : (n+1)^128 ≤ 2^23388
  · exact ImplicitJoint.CheckedBand.Row23328.certified theta root tail ⟨(lt_of_not_ge earlier).le,before23388⟩
  by_cases before23444 : (n+1)^128 ≤ 2^23444
  · exact ImplicitJoint.CheckedBand.Row23388.certified theta root tail ⟨(lt_of_not_ge before23388).le,before23444⟩
  by_cases before23500 : (n+1)^128 ≤ 2^23500
  · exact ImplicitJoint.CheckedBand.Row23444.certified theta root tail ⟨(lt_of_not_ge before23444).le,before23500⟩
  exact ImplicitJoint.CheckedBand.Row23500.certified theta root tail ⟨(lt_of_not_ge before23500).le,row.2⟩

#print axioms implicit_through_23552

end OppermannP2.HalfJoint
