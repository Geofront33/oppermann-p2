import OppermannP2.HalfJointImplicitBandThrough26140
import OppermannP2.HalfJointImplicitBandRow26140
import OppermannP2.HalfJointImplicitBandRow26148
import OppermannP2.HalfJointImplicitBandRow26156
import OppermannP2.HalfJointImplicitBandRow26164

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26172 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26172 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26140
  · exact implicit_through_26140 theta root tail ⟨row.1,earlier⟩
  by_cases before26148 : (n+1)^128 ≤ 2^26148
  · exact ImplicitJoint.CheckedBand.Row26140.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26148⟩
  by_cases before26156 : (n+1)^128 ≤ 2^26156
  · exact ImplicitJoint.CheckedBand.Row26148.certified theta root tail ⟨(lt_of_not_ge before26148).le,before26156⟩
  by_cases before26164 : (n+1)^128 ≤ 2^26164
  · exact ImplicitJoint.CheckedBand.Row26156.certified theta root tail ⟨(lt_of_not_ge before26156).le,before26164⟩
  exact ImplicitJoint.CheckedBand.Row26164.certified theta root tail ⟨(lt_of_not_ge before26164).le,row.2⟩

#print axioms implicit_through_26172

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26140_26172_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26140 26172 n) : HoldsAt n := by
  by_cases before26148 : (n+1)^128 ≤ 2^26148
  · exact ImplicitJoint.CheckedBand.Row26140.certified_of_mass massBound prefixError ⟨row.1,before26148⟩
  by_cases before26156 : (n+1)^128 ≤ 2^26156
  · exact ImplicitJoint.CheckedBand.Row26148.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26148).le,before26156⟩
  by_cases before26164 : (n+1)^128 ≤ 2^26164
  · exact ImplicitJoint.CheckedBand.Row26156.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26156).le,before26164⟩
  exact ImplicitJoint.CheckedBand.Row26164.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26164).le,row.2⟩

#print axioms implicit_band_26140_26172_of_mass

end OppermannP2.HalfJoint
