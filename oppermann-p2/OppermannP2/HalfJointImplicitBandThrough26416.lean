import OppermannP2.HalfJointImplicitBandThrough26404
import OppermannP2.HalfJointImplicitBandRow26404
import OppermannP2.HalfJointImplicitBandRow26408
import OppermannP2.HalfJointImplicitBandRow26412

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26416 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26416 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26404
  · exact implicit_through_26404 theta root tail ⟨row.1,earlier⟩
  by_cases before26408 : (n+1)^128 ≤ 2^26408
  · exact ImplicitJoint.CheckedBand.Row26404.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26408⟩
  by_cases before26412 : (n+1)^128 ≤ 2^26412
  · exact ImplicitJoint.CheckedBand.Row26408.certified theta root tail ⟨(lt_of_not_ge before26408).le,before26412⟩
  exact ImplicitJoint.CheckedBand.Row26412.certified theta root tail ⟨(lt_of_not_ge before26412).le,row.2⟩

#print axioms implicit_through_26416

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26404_26416_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26404 26416 n) : HoldsAt n := by
  by_cases before26408 : (n+1)^128 ≤ 2^26408
  · exact ImplicitJoint.CheckedBand.Row26404.certified_of_mass massBound prefixError ⟨row.1,before26408⟩
  by_cases before26412 : (n+1)^128 ≤ 2^26412
  · exact ImplicitJoint.CheckedBand.Row26408.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26408).le,before26412⟩
  exact ImplicitJoint.CheckedBand.Row26412.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26412).le,row.2⟩

#print axioms implicit_band_26404_26416_of_mass

end OppermannP2.HalfJoint
