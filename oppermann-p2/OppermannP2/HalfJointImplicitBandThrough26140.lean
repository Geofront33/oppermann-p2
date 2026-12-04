import OppermannP2.HalfJointImplicitBandThrough26108
import OppermannP2.HalfJointImplicitBandRow26108
import OppermannP2.HalfJointImplicitBandRow26116
import OppermannP2.HalfJointImplicitBandRow26124
import OppermannP2.HalfJointImplicitBandRow26132

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26140 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26140 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26108
  · exact implicit_through_26108 theta root tail ⟨row.1,earlier⟩
  by_cases before26116 : (n+1)^128 ≤ 2^26116
  · exact ImplicitJoint.CheckedBand.Row26108.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26116⟩
  by_cases before26124 : (n+1)^128 ≤ 2^26124
  · exact ImplicitJoint.CheckedBand.Row26116.certified theta root tail ⟨(lt_of_not_ge before26116).le,before26124⟩
  by_cases before26132 : (n+1)^128 ≤ 2^26132
  · exact ImplicitJoint.CheckedBand.Row26124.certified theta root tail ⟨(lt_of_not_ge before26124).le,before26132⟩
  exact ImplicitJoint.CheckedBand.Row26132.certified theta root tail ⟨(lt_of_not_ge before26132).le,row.2⟩

#print axioms implicit_through_26140

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26108_26140_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26108 26140 n) : HoldsAt n := by
  by_cases before26116 : (n+1)^128 ≤ 2^26116
  · exact ImplicitJoint.CheckedBand.Row26108.certified_of_mass massBound prefixError ⟨row.1,before26116⟩
  by_cases before26124 : (n+1)^128 ≤ 2^26124
  · exact ImplicitJoint.CheckedBand.Row26116.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26116).le,before26124⟩
  by_cases before26132 : (n+1)^128 ≤ 2^26132
  · exact ImplicitJoint.CheckedBand.Row26124.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26124).le,before26132⟩
  exact ImplicitJoint.CheckedBand.Row26132.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26132).le,row.2⟩

#print axioms implicit_band_26108_26140_of_mass

end OppermannP2.HalfJoint
