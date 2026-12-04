import OppermannP2.HalfJointImplicitMassThrough25716
import OppermannP2.HalfJointImplicitBandRow25716
import OppermannP2.HalfJointImplicitBandRow25736
import OppermannP2.HalfJointImplicitBandRow25756
import OppermannP2.HalfJointImplicitBandRow25772
import OppermannP2.HalfJointImplicitBandRow25788
import OppermannP2.HalfJointImplicitBandRow25804
import OppermannP2.HalfJointImplicitBandRow25820
import OppermannP2.HalfJointImplicitBandRow25836
import OppermannP2.HalfJointImplicitBandRow25852
import OppermannP2.HalfJointImplicitBandRow25868
import OppermannP2.HalfJointImplicitBandRow25884
import OppermannP2.HalfJointImplicitBandRow25900

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem implicit_mass_22636_through_25916 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 25916 n) : HoldsAt n := by
  by_cases before25716 : (n+1)^128 ≤ 2^25716
  · exact implicit_mass_22636_through_25716 massBound prefixError ⟨score.1,before25716⟩
  by_cases before25736 : (n+1)^128 ≤ 2^25736
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25716.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25716).le,before25736⟩
  by_cases before25756 : (n+1)^128 ≤ 2^25756
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25736.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25736).le,before25756⟩
  by_cases before25772 : (n+1)^128 ≤ 2^25772
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25756.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25756).le,before25772⟩
  by_cases before25788 : (n+1)^128 ≤ 2^25788
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25772.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25772).le,before25788⟩
  by_cases before25804 : (n+1)^128 ≤ 2^25804
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25788.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25788).le,before25804⟩
  by_cases before25820 : (n+1)^128 ≤ 2^25820
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25804.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25804).le,before25820⟩
  by_cases before25836 : (n+1)^128 ≤ 2^25836
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25820.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25820).le,before25836⟩
  by_cases before25852 : (n+1)^128 ≤ 2^25852
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25836.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25836).le,before25852⟩
  by_cases before25868 : (n+1)^128 ≤ 2^25868
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25852.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25852).le,before25868⟩
  by_cases before25884 : (n+1)^128 ≤ 2^25884
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25868.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25868).le,before25884⟩
  by_cases before25900 : (n+1)^128 ≤ 2^25900
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25884.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25884).le,before25900⟩
  exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25900.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25900).le,score.2⟩

#print axioms implicit_mass_22636_through_25916

end OppermannP2.HalfJoint.ImplicitJoint
