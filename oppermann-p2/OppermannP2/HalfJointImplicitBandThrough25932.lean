import OppermannP2.HalfJointImplicitBandThrough25868
import OppermannP2.HalfJointImplicitBandRow25868
import OppermannP2.HalfJointImplicitBandRow25884
import OppermannP2.HalfJointImplicitBandRow25900
import OppermannP2.HalfJointImplicitBandRow25916

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25932 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25932 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25868
  · exact implicit_through_25868 theta root tail ⟨row.1,earlier⟩
  by_cases before25884 : (n+1)^128 ≤ 2^25884
  · exact ImplicitJoint.CheckedBand.Row25868.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25884⟩
  by_cases before25900 : (n+1)^128 ≤ 2^25900
  · exact ImplicitJoint.CheckedBand.Row25884.certified theta root tail ⟨(lt_of_not_ge before25884).le,before25900⟩
  by_cases before25916 : (n+1)^128 ≤ 2^25916
  · exact ImplicitJoint.CheckedBand.Row25900.certified theta root tail ⟨(lt_of_not_ge before25900).le,before25916⟩
  exact ImplicitJoint.CheckedBand.Row25916.certified theta root tail ⟨(lt_of_not_ge before25916).le,row.2⟩

#print axioms implicit_through_25932

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25868_25932_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25868 25932 n) : HoldsAt n := by
  by_cases before25884 : (n+1)^128 ≤ 2^25884
  · exact ImplicitJoint.CheckedBand.Row25868.certified_of_mass massBound prefixError ⟨row.1,before25884⟩
  by_cases before25900 : (n+1)^128 ≤ 2^25900
  · exact ImplicitJoint.CheckedBand.Row25884.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25884).le,before25900⟩
  by_cases before25916 : (n+1)^128 ≤ 2^25916
  · exact ImplicitJoint.CheckedBand.Row25900.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25900).le,before25916⟩
  exact ImplicitJoint.CheckedBand.Row25916.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25916).le,row.2⟩

#print axioms implicit_band_25868_25932_of_mass

end OppermannP2.HalfJoint
