import OppermannP2.HalfJointImplicitBandThrough26308
import OppermannP2.HalfJointImplicitBandRow26308
import OppermannP2.HalfJointImplicitBandRow26312
import OppermannP2.HalfJointImplicitBandRow26316
import OppermannP2.HalfJointImplicitBandRow26320

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26324 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26324 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26308
  · exact implicit_through_26308 theta root tail ⟨row.1,earlier⟩
  by_cases before26312 : (n+1)^128 ≤ 2^26312
  · exact ImplicitJoint.CheckedBand.Row26308.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26312⟩
  by_cases before26316 : (n+1)^128 ≤ 2^26316
  · exact ImplicitJoint.CheckedBand.Row26312.certified theta root tail ⟨(lt_of_not_ge before26312).le,before26316⟩
  by_cases before26320 : (n+1)^128 ≤ 2^26320
  · exact ImplicitJoint.CheckedBand.Row26316.certified theta root tail ⟨(lt_of_not_ge before26316).le,before26320⟩
  exact ImplicitJoint.CheckedBand.Row26320.certified theta root tail ⟨(lt_of_not_ge before26320).le,row.2⟩

#print axioms implicit_through_26324

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26308_26324_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26308 26324 n) : HoldsAt n := by
  by_cases before26312 : (n+1)^128 ≤ 2^26312
  · exact ImplicitJoint.CheckedBand.Row26308.certified_of_mass massBound prefixError ⟨row.1,before26312⟩
  by_cases before26316 : (n+1)^128 ≤ 2^26316
  · exact ImplicitJoint.CheckedBand.Row26312.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26312).le,before26316⟩
  by_cases before26320 : (n+1)^128 ≤ 2^26320
  · exact ImplicitJoint.CheckedBand.Row26316.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26316).le,before26320⟩
  exact ImplicitJoint.CheckedBand.Row26320.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26320).le,row.2⟩

#print axioms implicit_band_26308_26324_of_mass

end OppermannP2.HalfJoint
