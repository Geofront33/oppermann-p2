import OppermannP2.HalfJointImplicitBandThrough25736
import OppermannP2.HalfJointImplicitBandRow25736
import OppermannP2.HalfJointImplicitBandRow25756
import OppermannP2.HalfJointImplicitBandRow25772
import OppermannP2.HalfJointImplicitBandRow25788

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25804 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25804 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25736
  · exact implicit_through_25736 theta root tail ⟨row.1,earlier⟩
  by_cases before25756 : (n+1)^128 ≤ 2^25756
  · exact ImplicitJoint.CheckedBand.Row25736.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25756⟩
  by_cases before25772 : (n+1)^128 ≤ 2^25772
  · exact ImplicitJoint.CheckedBand.Row25756.certified theta root tail ⟨(lt_of_not_ge before25756).le,before25772⟩
  by_cases before25788 : (n+1)^128 ≤ 2^25788
  · exact ImplicitJoint.CheckedBand.Row25772.certified theta root tail ⟨(lt_of_not_ge before25772).le,before25788⟩
  exact ImplicitJoint.CheckedBand.Row25788.certified theta root tail ⟨(lt_of_not_ge before25788).le,row.2⟩

#print axioms implicit_through_25804

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25736_25804_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25736 25804 n) : HoldsAt n := by
  by_cases before25756 : (n+1)^128 ≤ 2^25756
  · exact ImplicitJoint.CheckedBand.Row25736.certified_of_mass massBound prefixError ⟨row.1,before25756⟩
  by_cases before25772 : (n+1)^128 ≤ 2^25772
  · exact ImplicitJoint.CheckedBand.Row25756.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25756).le,before25772⟩
  by_cases before25788 : (n+1)^128 ≤ 2^25788
  · exact ImplicitJoint.CheckedBand.Row25772.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25772).le,before25788⟩
  exact ImplicitJoint.CheckedBand.Row25788.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25788).le,row.2⟩

#print axioms implicit_band_25736_25804_of_mass

end OppermannP2.HalfJoint
