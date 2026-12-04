import OppermannP2.HalfJointImplicitBandThrough26356
import OppermannP2.HalfJointImplicitBandRow26356
import OppermannP2.HalfJointImplicitBandRow26360
import OppermannP2.HalfJointImplicitBandRow26364
import OppermannP2.HalfJointImplicitBandRow26368

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26372 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26372 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26356
  · exact implicit_through_26356 theta root tail ⟨row.1,earlier⟩
  by_cases before26360 : (n+1)^128 ≤ 2^26360
  · exact ImplicitJoint.CheckedBand.Row26356.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26360⟩
  by_cases before26364 : (n+1)^128 ≤ 2^26364
  · exact ImplicitJoint.CheckedBand.Row26360.certified theta root tail ⟨(lt_of_not_ge before26360).le,before26364⟩
  by_cases before26368 : (n+1)^128 ≤ 2^26368
  · exact ImplicitJoint.CheckedBand.Row26364.certified theta root tail ⟨(lt_of_not_ge before26364).le,before26368⟩
  exact ImplicitJoint.CheckedBand.Row26368.certified theta root tail ⟨(lt_of_not_ge before26368).le,row.2⟩

#print axioms implicit_through_26372

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26356_26372_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26356 26372 n) : HoldsAt n := by
  by_cases before26360 : (n+1)^128 ≤ 2^26360
  · exact ImplicitJoint.CheckedBand.Row26356.certified_of_mass massBound prefixError ⟨row.1,before26360⟩
  by_cases before26364 : (n+1)^128 ≤ 2^26364
  · exact ImplicitJoint.CheckedBand.Row26360.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26360).le,before26364⟩
  by_cases before26368 : (n+1)^128 ≤ 2^26368
  · exact ImplicitJoint.CheckedBand.Row26364.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26364).le,before26368⟩
  exact ImplicitJoint.CheckedBand.Row26368.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26368).le,row.2⟩

#print axioms implicit_band_26356_26372_of_mass

end OppermannP2.HalfJoint
