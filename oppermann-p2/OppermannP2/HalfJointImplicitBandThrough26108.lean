import OppermannP2.HalfJointImplicitBandThrough26076
import OppermannP2.HalfJointImplicitBandRow26076
import OppermannP2.HalfJointImplicitBandRow26088
import OppermannP2.HalfJointImplicitBandRow26096
import OppermannP2.HalfJointImplicitBandRow26104

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26108 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26108 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26076
  · exact implicit_through_26076 theta root tail ⟨row.1,earlier⟩
  by_cases before26088 : (n+1)^128 ≤ 2^26088
  · exact ImplicitJoint.CheckedBand.Row26076.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26088⟩
  by_cases before26096 : (n+1)^128 ≤ 2^26096
  · exact ImplicitJoint.CheckedBand.Row26088.certified theta root tail ⟨(lt_of_not_ge before26088).le,before26096⟩
  by_cases before26104 : (n+1)^128 ≤ 2^26104
  · exact ImplicitJoint.CheckedBand.Row26096.certified theta root tail ⟨(lt_of_not_ge before26096).le,before26104⟩
  exact ImplicitJoint.CheckedBand.Row26104.certified theta root tail ⟨(lt_of_not_ge before26104).le,row.2⟩

#print axioms implicit_through_26108

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26076_26108_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26076 26108 n) : HoldsAt n := by
  by_cases before26088 : (n+1)^128 ≤ 2^26088
  · exact ImplicitJoint.CheckedBand.Row26076.certified_of_mass massBound prefixError ⟨row.1,before26088⟩
  by_cases before26096 : (n+1)^128 ≤ 2^26096
  · exact ImplicitJoint.CheckedBand.Row26088.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26088).le,before26096⟩
  by_cases before26104 : (n+1)^128 ≤ 2^26104
  · exact ImplicitJoint.CheckedBand.Row26096.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26096).le,before26104⟩
  exact ImplicitJoint.CheckedBand.Row26104.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26104).le,row.2⟩

#print axioms implicit_band_26076_26108_of_mass

end OppermannP2.HalfJoint
