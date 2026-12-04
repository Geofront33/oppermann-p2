import OppermannP2.HalfJointImplicitBandThrough26388
import OppermannP2.HalfJointImplicitBandRow26388
import OppermannP2.HalfJointImplicitBandRow26392
import OppermannP2.HalfJointImplicitBandRow26396
import OppermannP2.HalfJointImplicitBandRow26400

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26404 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26404 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26388
  · exact implicit_through_26388 theta root tail ⟨row.1,earlier⟩
  by_cases before26392 : (n+1)^128 ≤ 2^26392
  · exact ImplicitJoint.CheckedBand.Row26388.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26392⟩
  by_cases before26396 : (n+1)^128 ≤ 2^26396
  · exact ImplicitJoint.CheckedBand.Row26392.certified theta root tail ⟨(lt_of_not_ge before26392).le,before26396⟩
  by_cases before26400 : (n+1)^128 ≤ 2^26400
  · exact ImplicitJoint.CheckedBand.Row26396.certified theta root tail ⟨(lt_of_not_ge before26396).le,before26400⟩
  exact ImplicitJoint.CheckedBand.Row26400.certified theta root tail ⟨(lt_of_not_ge before26400).le,row.2⟩

#print axioms implicit_through_26404

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26388_26404_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26388 26404 n) : HoldsAt n := by
  by_cases before26392 : (n+1)^128 ≤ 2^26392
  · exact ImplicitJoint.CheckedBand.Row26388.certified_of_mass massBound prefixError ⟨row.1,before26392⟩
  by_cases before26396 : (n+1)^128 ≤ 2^26396
  · exact ImplicitJoint.CheckedBand.Row26392.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26392).le,before26396⟩
  by_cases before26400 : (n+1)^128 ≤ 2^26400
  · exact ImplicitJoint.CheckedBand.Row26396.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26396).le,before26400⟩
  exact ImplicitJoint.CheckedBand.Row26400.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26400).le,row.2⟩

#print axioms implicit_band_26388_26404_of_mass

end OppermannP2.HalfJoint
