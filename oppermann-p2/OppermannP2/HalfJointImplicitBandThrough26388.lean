import OppermannP2.HalfJointImplicitBandThrough26372
import OppermannP2.HalfJointImplicitBandRow26372
import OppermannP2.HalfJointImplicitBandRow26376
import OppermannP2.HalfJointImplicitBandRow26380
import OppermannP2.HalfJointImplicitBandRow26384

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26388 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26388 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26372
  · exact implicit_through_26372 theta root tail ⟨row.1,earlier⟩
  by_cases before26376 : (n+1)^128 ≤ 2^26376
  · exact ImplicitJoint.CheckedBand.Row26372.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26376⟩
  by_cases before26380 : (n+1)^128 ≤ 2^26380
  · exact ImplicitJoint.CheckedBand.Row26376.certified theta root tail ⟨(lt_of_not_ge before26376).le,before26380⟩
  by_cases before26384 : (n+1)^128 ≤ 2^26384
  · exact ImplicitJoint.CheckedBand.Row26380.certified theta root tail ⟨(lt_of_not_ge before26380).le,before26384⟩
  exact ImplicitJoint.CheckedBand.Row26384.certified theta root tail ⟨(lt_of_not_ge before26384).le,row.2⟩

#print axioms implicit_through_26388

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26372_26388_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26372 26388 n) : HoldsAt n := by
  by_cases before26376 : (n+1)^128 ≤ 2^26376
  · exact ImplicitJoint.CheckedBand.Row26372.certified_of_mass massBound prefixError ⟨row.1,before26376⟩
  by_cases before26380 : (n+1)^128 ≤ 2^26380
  · exact ImplicitJoint.CheckedBand.Row26376.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26376).le,before26380⟩
  by_cases before26384 : (n+1)^128 ≤ 2^26384
  · exact ImplicitJoint.CheckedBand.Row26380.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26380).le,before26384⟩
  exact ImplicitJoint.CheckedBand.Row26384.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26384).le,row.2⟩

#print axioms implicit_band_26372_26388_of_mass

end OppermannP2.HalfJoint
