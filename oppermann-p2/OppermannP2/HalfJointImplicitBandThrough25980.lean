import OppermannP2.HalfJointImplicitBandThrough25932
import OppermannP2.HalfJointImplicitBandRow25932
import OppermannP2.HalfJointImplicitBandRow25944
import OppermannP2.HalfJointImplicitBandRow25956
import OppermannP2.HalfJointImplicitBandRow25968

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25980 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25980 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25932
  · exact implicit_through_25932 theta root tail ⟨row.1,earlier⟩
  by_cases before25944 : (n+1)^128 ≤ 2^25944
  · exact ImplicitJoint.CheckedBand.Row25932.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25944⟩
  by_cases before25956 : (n+1)^128 ≤ 2^25956
  · exact ImplicitJoint.CheckedBand.Row25944.certified theta root tail ⟨(lt_of_not_ge before25944).le,before25956⟩
  by_cases before25968 : (n+1)^128 ≤ 2^25968
  · exact ImplicitJoint.CheckedBand.Row25956.certified theta root tail ⟨(lt_of_not_ge before25956).le,before25968⟩
  exact ImplicitJoint.CheckedBand.Row25968.certified theta root tail ⟨(lt_of_not_ge before25968).le,row.2⟩

#print axioms implicit_through_25980

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25932_25980_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25932 25980 n) : HoldsAt n := by
  by_cases before25944 : (n+1)^128 ≤ 2^25944
  · exact ImplicitJoint.CheckedBand.Row25932.certified_of_mass massBound prefixError ⟨row.1,before25944⟩
  by_cases before25956 : (n+1)^128 ≤ 2^25956
  · exact ImplicitJoint.CheckedBand.Row25944.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25944).le,before25956⟩
  by_cases before25968 : (n+1)^128 ≤ 2^25968
  · exact ImplicitJoint.CheckedBand.Row25956.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25956).le,before25968⟩
  exact ImplicitJoint.CheckedBand.Row25968.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25968).le,row.2⟩

#print axioms implicit_band_25932_25980_of_mass

end OppermannP2.HalfJoint
