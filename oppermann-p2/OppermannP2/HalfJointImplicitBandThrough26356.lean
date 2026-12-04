import OppermannP2.HalfJointImplicitBandThrough26340
import OppermannP2.HalfJointImplicitBandRow26340
import OppermannP2.HalfJointImplicitBandRow26344
import OppermannP2.HalfJointImplicitBandRow26348
import OppermannP2.HalfJointImplicitBandRow26352

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26356 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26356 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26340
  · exact implicit_through_26340 theta root tail ⟨row.1,earlier⟩
  by_cases before26344 : (n+1)^128 ≤ 2^26344
  · exact ImplicitJoint.CheckedBand.Row26340.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26344⟩
  by_cases before26348 : (n+1)^128 ≤ 2^26348
  · exact ImplicitJoint.CheckedBand.Row26344.certified theta root tail ⟨(lt_of_not_ge before26344).le,before26348⟩
  by_cases before26352 : (n+1)^128 ≤ 2^26352
  · exact ImplicitJoint.CheckedBand.Row26348.certified theta root tail ⟨(lt_of_not_ge before26348).le,before26352⟩
  exact ImplicitJoint.CheckedBand.Row26352.certified theta root tail ⟨(lt_of_not_ge before26352).le,row.2⟩

#print axioms implicit_through_26356

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26340_26356_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26340 26356 n) : HoldsAt n := by
  by_cases before26344 : (n+1)^128 ≤ 2^26344
  · exact ImplicitJoint.CheckedBand.Row26340.certified_of_mass massBound prefixError ⟨row.1,before26344⟩
  by_cases before26348 : (n+1)^128 ≤ 2^26348
  · exact ImplicitJoint.CheckedBand.Row26344.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26344).le,before26348⟩
  by_cases before26352 : (n+1)^128 ≤ 2^26352
  · exact ImplicitJoint.CheckedBand.Row26348.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26348).le,before26352⟩
  exact ImplicitJoint.CheckedBand.Row26352.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26352).le,row.2⟩

#print axioms implicit_band_26340_26356_of_mass

end OppermannP2.HalfJoint
