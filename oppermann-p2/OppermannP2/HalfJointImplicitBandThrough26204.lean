import OppermannP2.HalfJointImplicitBandThrough26172
import OppermannP2.HalfJointImplicitBandRow26172
import OppermannP2.HalfJointImplicitBandRow26180
import OppermannP2.HalfJointImplicitBandRow26188
import OppermannP2.HalfJointImplicitBandRow26196

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26204 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26204 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26172
  · exact implicit_through_26172 theta root tail ⟨row.1,earlier⟩
  by_cases before26180 : (n+1)^128 ≤ 2^26180
  · exact ImplicitJoint.CheckedBand.Row26172.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26180⟩
  by_cases before26188 : (n+1)^128 ≤ 2^26188
  · exact ImplicitJoint.CheckedBand.Row26180.certified theta root tail ⟨(lt_of_not_ge before26180).le,before26188⟩
  by_cases before26196 : (n+1)^128 ≤ 2^26196
  · exact ImplicitJoint.CheckedBand.Row26188.certified theta root tail ⟨(lt_of_not_ge before26188).le,before26196⟩
  exact ImplicitJoint.CheckedBand.Row26196.certified theta root tail ⟨(lt_of_not_ge before26196).le,row.2⟩

#print axioms implicit_through_26204

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26172_26204_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26172 26204 n) : HoldsAt n := by
  by_cases before26180 : (n+1)^128 ≤ 2^26180
  · exact ImplicitJoint.CheckedBand.Row26172.certified_of_mass massBound prefixError ⟨row.1,before26180⟩
  by_cases before26188 : (n+1)^128 ≤ 2^26188
  · exact ImplicitJoint.CheckedBand.Row26180.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26180).le,before26188⟩
  by_cases before26196 : (n+1)^128 ≤ 2^26196
  · exact ImplicitJoint.CheckedBand.Row26188.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26188).le,before26196⟩
  exact ImplicitJoint.CheckedBand.Row26196.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26196).le,row.2⟩

#print axioms implicit_band_26172_26204_of_mass

end OppermannP2.HalfJoint
