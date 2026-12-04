import OppermannP2.HalfJointImplicitBandThrough24020
import OppermannP2.HalfJointImplicitBandRow24020
import OppermannP2.HalfJointImplicitBandRow24048
import OppermannP2.HalfJointImplicitBandRow24072
import OppermannP2.HalfJointImplicitBandRow24096

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24120 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24120 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24020
  · exact implicit_through_24020 theta root tail ⟨row.1,earlier⟩
  by_cases before24048 : (n+1)^128 ≤ 2^24048
  · exact ImplicitJoint.CheckedBand.Row24020.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24048⟩
  by_cases before24072 : (n+1)^128 ≤ 2^24072
  · exact ImplicitJoint.CheckedBand.Row24048.certified theta root tail ⟨(lt_of_not_ge before24048).le,before24072⟩
  by_cases before24096 : (n+1)^128 ≤ 2^24096
  · exact ImplicitJoint.CheckedBand.Row24072.certified theta root tail ⟨(lt_of_not_ge before24072).le,before24096⟩
  exact ImplicitJoint.CheckedBand.Row24096.certified theta root tail ⟨(lt_of_not_ge before24096).le,row.2⟩

#print axioms implicit_through_24120

end OppermannP2.HalfJoint
