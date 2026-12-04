import OppermannP2.HalfJointImplicitBandThrough26028
import OppermannP2.HalfJointImplicitBandRow26028
import OppermannP2.HalfJointImplicitBandRow26040
import OppermannP2.HalfJointImplicitBandRow26052
import OppermannP2.HalfJointImplicitBandRow26064

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26076 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26076 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26028
  · exact implicit_through_26028 theta root tail ⟨row.1,earlier⟩
  by_cases before26040 : (n+1)^128 ≤ 2^26040
  · exact ImplicitJoint.CheckedBand.Row26028.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26040⟩
  by_cases before26052 : (n+1)^128 ≤ 2^26052
  · exact ImplicitJoint.CheckedBand.Row26040.certified theta root tail ⟨(lt_of_not_ge before26040).le,before26052⟩
  by_cases before26064 : (n+1)^128 ≤ 2^26064
  · exact ImplicitJoint.CheckedBand.Row26052.certified theta root tail ⟨(lt_of_not_ge before26052).le,before26064⟩
  exact ImplicitJoint.CheckedBand.Row26064.certified theta root tail ⟨(lt_of_not_ge before26064).le,row.2⟩

#print axioms implicit_through_26076

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26028_26076_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26028 26076 n) : HoldsAt n := by
  by_cases before26040 : (n+1)^128 ≤ 2^26040
  · exact ImplicitJoint.CheckedBand.Row26028.certified_of_mass massBound prefixError ⟨row.1,before26040⟩
  by_cases before26052 : (n+1)^128 ≤ 2^26052
  · exact ImplicitJoint.CheckedBand.Row26040.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26040).le,before26052⟩
  by_cases before26064 : (n+1)^128 ≤ 2^26064
  · exact ImplicitJoint.CheckedBand.Row26052.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26052).le,before26064⟩
  exact ImplicitJoint.CheckedBand.Row26064.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26064).le,row.2⟩

#print axioms implicit_band_26028_26076_of_mass

end OppermannP2.HalfJoint
