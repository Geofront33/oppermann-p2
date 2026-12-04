import OppermannP2.HalfJointImplicitMassThrough26064
import OppermannP2.HalfJointImplicitBandRow26064
import OppermannP2.HalfJointImplicitBandRow26076
import OppermannP2.HalfJointImplicitBandRow26088
import OppermannP2.HalfJointImplicitBandRow26096
import OppermannP2.HalfJointImplicitBandRow26104

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem implicit_mass_22636_through_26108 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 26108 n) : HoldsAt n := by
  by_cases before26064 : (n+1)^128 ≤ 2^26064
  · exact implicit_mass_22636_through_26064 massBound prefixError ⟨score.1,before26064⟩
  by_cases before26076 : (n+1)^128 ≤ 2^26076
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26064.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26064).le,before26076⟩
  by_cases before26088 : (n+1)^128 ≤ 2^26088
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26076.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26076).le,before26088⟩
  by_cases before26096 : (n+1)^128 ≤ 2^26096
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26088.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26088).le,before26096⟩
  by_cases before26104 : (n+1)^128 ≤ 2^26104
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26096.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26096).le,before26104⟩
  exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26104.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26104).le,score.2⟩

#print axioms implicit_mass_22636_through_26108

end OppermannP2.HalfJoint.ImplicitJoint
