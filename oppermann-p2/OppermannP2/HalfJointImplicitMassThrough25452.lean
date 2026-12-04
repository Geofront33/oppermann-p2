import OppermannP2.HalfJointImplicitMassThrough25100
import OppermannP2.HalfJointImplicitBandRow25100
import OppermannP2.HalfJointImplicitBandRow25132
import OppermannP2.HalfJointImplicitBandRow25164
import OppermannP2.HalfJointImplicitBandRow25196
import OppermannP2.HalfJointImplicitBandRow25228
import OppermannP2.HalfJointImplicitBandRow25260
import OppermannP2.HalfJointImplicitBandRow25288
import OppermannP2.HalfJointImplicitBandRow25316
import OppermannP2.HalfJointImplicitBandRow25344
import OppermannP2.HalfJointImplicitBandRow25372
import OppermannP2.HalfJointImplicitBandRow25400
import OppermannP2.HalfJointImplicitBandRow25428

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem implicit_mass_22636_through_25452 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 25452 n) : HoldsAt n := by
  by_cases before25100 : (n+1)^128 ≤ 2^25100
  · exact implicit_mass_22636_through_25100 massBound prefixError ⟨score.1,before25100⟩
  by_cases before25132 : (n+1)^128 ≤ 2^25132
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25100.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25100).le,before25132⟩
  by_cases before25164 : (n+1)^128 ≤ 2^25164
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25132.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25132).le,before25164⟩
  by_cases before25196 : (n+1)^128 ≤ 2^25196
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25164.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25164).le,before25196⟩
  by_cases before25228 : (n+1)^128 ≤ 2^25228
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25196.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25196).le,before25228⟩
  by_cases before25260 : (n+1)^128 ≤ 2^25260
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25228.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25228).le,before25260⟩
  by_cases before25288 : (n+1)^128 ≤ 2^25288
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25260.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25260).le,before25288⟩
  by_cases before25316 : (n+1)^128 ≤ 2^25316
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25288.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25288).le,before25316⟩
  by_cases before25344 : (n+1)^128 ≤ 2^25344
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25316.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25316).le,before25344⟩
  by_cases before25372 : (n+1)^128 ≤ 2^25372
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25344.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25344).le,before25372⟩
  by_cases before25400 : (n+1)^128 ≤ 2^25400
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25372.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25372).le,before25400⟩
  by_cases before25428 : (n+1)^128 ≤ 2^25428
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25400.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25400).le,before25428⟩
  exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row25428.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25428).le,score.2⟩

#print axioms implicit_mass_22636_through_25452

end OppermannP2.HalfJoint.ImplicitJoint
