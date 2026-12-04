import OppermannP2.HalfJointImplicitMassThrough25916
import OppermannP2.HalfJointImplicitBandRow25916
import OppermannP2.HalfJointImplicitBandRow25932
import OppermannP2.HalfJointImplicitBandRow25944
import OppermannP2.HalfJointImplicitBandRow25956
import OppermannP2.HalfJointImplicitBandRow25968
import OppermannP2.HalfJointImplicitBandRow25980
import OppermannP2.HalfJointImplicitBandRow25992
import OppermannP2.HalfJointImplicitBandRow26004
import OppermannP2.HalfJointImplicitBandRow26016
import OppermannP2.HalfJointImplicitBandRow26028
import OppermannP2.HalfJointImplicitBandRow26040
import OppermannP2.HalfJointImplicitBandRow26052

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem implicit_mass_22636_through_26064 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 26064 n) : HoldsAt n := by
  by_cases before25916 : (n+1)^128 ≤ 2^25916
  · exact implicit_mass_22636_through_25916 massBound prefixError ⟨score.1,before25916⟩
  by_cases before25932 : (n+1)^128 ≤ 2^25932
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25916.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25916).le,before25932⟩
  by_cases before25944 : (n+1)^128 ≤ 2^25944
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25932.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25932).le,before25944⟩
  by_cases before25956 : (n+1)^128 ≤ 2^25956
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25944.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25944).le,before25956⟩
  by_cases before25968 : (n+1)^128 ≤ 2^25968
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25956.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25956).le,before25968⟩
  by_cases before25980 : (n+1)^128 ≤ 2^25980
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25968.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25968).le,before25980⟩
  by_cases before25992 : (n+1)^128 ≤ 2^25992
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25980.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25980).le,before25992⟩
  by_cases before26004 : (n+1)^128 ≤ 2^26004
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25992.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25992).le,before26004⟩
  by_cases before26016 : (n+1)^128 ≤ 2^26016
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26004.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26004).le,before26016⟩
  by_cases before26028 : (n+1)^128 ≤ 2^26028
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26016.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26016).le,before26028⟩
  by_cases before26040 : (n+1)^128 ≤ 2^26040
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26028.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26028).le,before26040⟩
  by_cases before26052 : (n+1)^128 ≤ 2^26052
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26040.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26040).le,before26052⟩
  exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26052.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26052).le,score.2⟩

#print axioms implicit_mass_22636_through_26064

end OppermannP2.HalfJoint.ImplicitJoint
