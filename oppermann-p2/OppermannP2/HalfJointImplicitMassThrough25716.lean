import OppermannP2.HalfJointImplicitMassThrough25452
import OppermannP2.HalfJointImplicitBandRow25452
import OppermannP2.HalfJointImplicitBandRow25476
import OppermannP2.HalfJointImplicitBandRow25500
import OppermannP2.HalfJointImplicitBandRow25524
import OppermannP2.HalfJointImplicitBandRow25548
import OppermannP2.HalfJointImplicitBandRow25572
import OppermannP2.HalfJointImplicitBandRow25596
import OppermannP2.HalfJointImplicitBandRow25616
import OppermannP2.HalfJointImplicitBandRow25636
import OppermannP2.HalfJointImplicitBandRow25656
import OppermannP2.HalfJointImplicitBandRow25676
import OppermannP2.HalfJointImplicitBandRow25696

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem implicit_mass_22636_through_25716 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 25716 n) : HoldsAt n := by
  by_cases before25452 : (n+1)^128 ≤ 2^25452
  · exact implicit_mass_22636_through_25452 massBound prefixError ⟨score.1,before25452⟩
  by_cases before25476 : (n+1)^128 ≤ 2^25476
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25452.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25452).le,before25476⟩
  by_cases before25500 : (n+1)^128 ≤ 2^25500
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25476.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25476).le,before25500⟩
  by_cases before25524 : (n+1)^128 ≤ 2^25524
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25500.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25500).le,before25524⟩
  by_cases before25548 : (n+1)^128 ≤ 2^25548
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25524.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25524).le,before25548⟩
  by_cases before25572 : (n+1)^128 ≤ 2^25572
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25548.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25548).le,before25572⟩
  by_cases before25596 : (n+1)^128 ≤ 2^25596
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25572.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25572).le,before25596⟩
  by_cases before25616 : (n+1)^128 ≤ 2^25616
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25596.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25596).le,before25616⟩
  by_cases before25636 : (n+1)^128 ≤ 2^25636
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25616.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25616).le,before25636⟩
  by_cases before25656 : (n+1)^128 ≤ 2^25656
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25636.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25636).le,before25656⟩
  by_cases before25676 : (n+1)^128 ≤ 2^25676
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25656.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25656).le,before25676⟩
  by_cases before25696 : (n+1)^128 ≤ 2^25696
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25676.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25676).le,before25696⟩
  exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25696.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25696).le,score.2⟩

#print axioms implicit_mass_22636_through_25716

end OppermannP2.HalfJoint.ImplicitJoint
