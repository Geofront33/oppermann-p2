import OppermannP2.HalfJointImplicitBandThrough25804
import OppermannP2.HalfJointImplicitBandRow25804
import OppermannP2.HalfJointImplicitBandRow25820
import OppermannP2.HalfJointImplicitBandRow25836
import OppermannP2.HalfJointImplicitBandRow25852

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25868 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25868 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25804
  · exact implicit_through_25804 theta root tail ⟨row.1,earlier⟩
  by_cases before25820 : (n+1)^128 ≤ 2^25820
  · exact ImplicitJoint.CheckedBand.Row25804.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25820⟩
  by_cases before25836 : (n+1)^128 ≤ 2^25836
  · exact ImplicitJoint.CheckedBand.Row25820.certified theta root tail ⟨(lt_of_not_ge before25820).le,before25836⟩
  by_cases before25852 : (n+1)^128 ≤ 2^25852
  · exact ImplicitJoint.CheckedBand.Row25836.certified theta root tail ⟨(lt_of_not_ge before25836).le,before25852⟩
  exact ImplicitJoint.CheckedBand.Row25852.certified theta root tail ⟨(lt_of_not_ge before25852).le,row.2⟩

#print axioms implicit_through_25868

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25804_25868_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25804 25868 n) : HoldsAt n := by
  by_cases before25820 : (n+1)^128 ≤ 2^25820
  · exact ImplicitJoint.CheckedBand.Row25804.certified_of_mass massBound prefixError ⟨row.1,before25820⟩
  by_cases before25836 : (n+1)^128 ≤ 2^25836
  · exact ImplicitJoint.CheckedBand.Row25820.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25820).le,before25836⟩
  by_cases before25852 : (n+1)^128 ≤ 2^25852
  · exact ImplicitJoint.CheckedBand.Row25836.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25836).le,before25852⟩
  exact ImplicitJoint.CheckedBand.Row25852.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25852).le,row.2⟩

#print axioms implicit_band_25804_25868_of_mass

end OppermannP2.HalfJoint
