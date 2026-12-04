import OppermannP2.HalfJointImplicitBandThrough25372
import OppermannP2.HalfJointImplicitBandRow25372
import OppermannP2.HalfJointImplicitBandRow25400
import OppermannP2.HalfJointImplicitBandRow25428
import OppermannP2.HalfJointImplicitBandRow25452

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25476 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25476 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25372
  · exact implicit_through_25372 theta root tail ⟨row.1,earlier⟩
  by_cases before25400 : (n+1)^128 ≤ 2^25400
  · exact ImplicitJoint.CheckedBand.Row25372.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25400⟩
  by_cases before25428 : (n+1)^128 ≤ 2^25428
  · exact ImplicitJoint.CheckedBand.Row25400.certified theta root tail ⟨(lt_of_not_ge before25400).le,before25428⟩
  by_cases before25452 : (n+1)^128 ≤ 2^25452
  · exact ImplicitJoint.CheckedBand.Row25428.certified theta root tail ⟨(lt_of_not_ge before25428).le,before25452⟩
  exact ImplicitJoint.CheckedBand.Row25452.certified theta root tail ⟨(lt_of_not_ge before25452).le,row.2⟩

#print axioms implicit_through_25476

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25372_25476_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25372 25476 n) : HoldsAt n := by
  by_cases before25400 : (n+1)^128 ≤ 2^25400
  · exact ImplicitJoint.CheckedBand.Row25372.certified_of_mass massBound prefixError ⟨row.1,before25400⟩
  by_cases before25428 : (n+1)^128 ≤ 2^25428
  · exact ImplicitJoint.CheckedBand.Row25400.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25400).le,before25428⟩
  by_cases before25452 : (n+1)^128 ≤ 2^25452
  · exact ImplicitJoint.CheckedBand.Row25428.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25428).le,before25452⟩
  exact ImplicitJoint.CheckedBand.Row25452.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25452).le,row.2⟩

#print axioms implicit_band_25372_25476_of_mass

end OppermannP2.HalfJoint
