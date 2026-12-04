import OppermannP2.HalfJointImplicitMassThrough24644
import OppermannP2.HalfJointImplicitBandRow24644
import OppermannP2.HalfJointImplicitBandRow24688
import OppermannP2.HalfJointImplicitBandRow24728
import OppermannP2.HalfJointImplicitBandRow24768
import OppermannP2.HalfJointImplicitBandRow24808
import OppermannP2.HalfJointImplicitBandRow24848
import OppermannP2.HalfJointImplicitBandRow24888
import OppermannP2.HalfJointImplicitBandRow24924
import OppermannP2.HalfJointImplicitBandRow24960
import OppermannP2.HalfJointImplicitBandRow24996
import OppermannP2.HalfJointImplicitBandRow25032
import OppermannP2.HalfJointImplicitBandRow25068

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem implicit_mass_22636_through_25100 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 25100 n) : HoldsAt n := by
  by_cases before24644 : (n+1)^128 ≤ 2^24644
  · exact implicit_mass_22636_through_24644 massBound prefixError ⟨score.1,before24644⟩
  by_cases before24688 : (n+1)^128 ≤ 2^24688
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24644.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24644).le,before24688⟩
  by_cases before24728 : (n+1)^128 ≤ 2^24728
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24688.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24688).le,before24728⟩
  by_cases before24768 : (n+1)^128 ≤ 2^24768
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24728.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24728).le,before24768⟩
  by_cases before24808 : (n+1)^128 ≤ 2^24808
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24768.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24768).le,before24808⟩
  by_cases before24848 : (n+1)^128 ≤ 2^24848
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24808.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24808).le,before24848⟩
  by_cases before24888 : (n+1)^128 ≤ 2^24888
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24848.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24848).le,before24888⟩
  by_cases before24924 : (n+1)^128 ≤ 2^24924
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24888.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24888).le,before24924⟩
  by_cases before24960 : (n+1)^128 ≤ 2^24960
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24924.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24924).le,before24960⟩
  by_cases before24996 : (n+1)^128 ≤ 2^24996
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24960.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24960).le,before24996⟩
  by_cases before25032 : (n+1)^128 ≤ 2^25032
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24996.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24996).le,before25032⟩
  by_cases before25068 : (n+1)^128 ≤ 2^25068
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25032.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25032).le,before25068⟩
  exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25068.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25068).le,score.2⟩

#print axioms implicit_mass_22636_through_25100

end OppermannP2.HalfJoint.ImplicitJoint
