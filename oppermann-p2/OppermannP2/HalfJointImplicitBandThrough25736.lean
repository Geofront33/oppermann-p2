import OppermannP2.HalfJointImplicitBandThrough25656
import OppermannP2.HalfJointImplicitBandRow25656
import OppermannP2.HalfJointImplicitBandRow25676
import OppermannP2.HalfJointImplicitBandRow25696
import OppermannP2.HalfJointImplicitBandRow25716

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25736 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25736 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25656
  · exact implicit_through_25656 theta root tail ⟨row.1,earlier⟩
  by_cases before25676 : (n+1)^128 ≤ 2^25676
  · exact ImplicitJoint.CheckedBand.Row25656.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25676⟩
  by_cases before25696 : (n+1)^128 ≤ 2^25696
  · exact ImplicitJoint.CheckedBand.Row25676.certified theta root tail ⟨(lt_of_not_ge before25676).le,before25696⟩
  by_cases before25716 : (n+1)^128 ≤ 2^25716
  · exact ImplicitJoint.CheckedBand.Row25696.certified theta root tail ⟨(lt_of_not_ge before25696).le,before25716⟩
  exact ImplicitJoint.CheckedBand.Row25716.certified theta root tail ⟨(lt_of_not_ge before25716).le,row.2⟩

#print axioms implicit_through_25736

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25656_25736_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25656 25736 n) : HoldsAt n := by
  by_cases before25676 : (n+1)^128 ≤ 2^25676
  · exact ImplicitJoint.CheckedBand.Row25656.certified_of_mass massBound prefixError ⟨row.1,before25676⟩
  by_cases before25696 : (n+1)^128 ≤ 2^25696
  · exact ImplicitJoint.CheckedBand.Row25676.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25676).le,before25696⟩
  by_cases before25716 : (n+1)^128 ≤ 2^25716
  · exact ImplicitJoint.CheckedBand.Row25696.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25696).le,before25716⟩
  exact ImplicitJoint.CheckedBand.Row25716.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25716).le,row.2⟩

#print axioms implicit_band_25656_25736_of_mass

end OppermannP2.HalfJoint
