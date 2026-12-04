import OppermannP2.HalfJointImplicitBandThrough25572
import OppermannP2.HalfJointImplicitBandRow25572
import OppermannP2.HalfJointImplicitBandRow25596
import OppermannP2.HalfJointImplicitBandRow25616
import OppermannP2.HalfJointImplicitBandRow25636

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25656 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25656 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25572
  · exact implicit_through_25572 theta root tail ⟨row.1,earlier⟩
  by_cases before25596 : (n+1)^128 ≤ 2^25596
  · exact ImplicitJoint.CheckedBand.Row25572.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25596⟩
  by_cases before25616 : (n+1)^128 ≤ 2^25616
  · exact ImplicitJoint.CheckedBand.Row25596.certified theta root tail ⟨(lt_of_not_ge before25596).le,before25616⟩
  by_cases before25636 : (n+1)^128 ≤ 2^25636
  · exact ImplicitJoint.CheckedBand.Row25616.certified theta root tail ⟨(lt_of_not_ge before25616).le,before25636⟩
  exact ImplicitJoint.CheckedBand.Row25636.certified theta root tail ⟨(lt_of_not_ge before25636).le,row.2⟩

#print axioms implicit_through_25656

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25572_25656_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25572 25656 n) : HoldsAt n := by
  by_cases before25596 : (n+1)^128 ≤ 2^25596
  · exact ImplicitJoint.CheckedBand.Row25572.certified_of_mass massBound prefixError ⟨row.1,before25596⟩
  by_cases before25616 : (n+1)^128 ≤ 2^25616
  · exact ImplicitJoint.CheckedBand.Row25596.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25596).le,before25616⟩
  by_cases before25636 : (n+1)^128 ≤ 2^25636
  · exact ImplicitJoint.CheckedBand.Row25616.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25616).le,before25636⟩
  exact ImplicitJoint.CheckedBand.Row25636.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25636).le,row.2⟩

#print axioms implicit_band_25572_25656_of_mass

end OppermannP2.HalfJoint
