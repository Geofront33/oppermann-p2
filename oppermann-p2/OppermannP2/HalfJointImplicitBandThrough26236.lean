import OppermannP2.HalfJointImplicitBandThrough26204
import OppermannP2.HalfJointImplicitBandRow26204
import OppermannP2.HalfJointImplicitBandRow26212
import OppermannP2.HalfJointImplicitBandRow26220
import OppermannP2.HalfJointImplicitBandRow26228

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26236 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26236 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26204
  · exact implicit_through_26204 theta root tail ⟨row.1,earlier⟩
  by_cases before26212 : (n+1)^128 ≤ 2^26212
  · exact ImplicitJoint.CheckedBand.Row26204.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26212⟩
  by_cases before26220 : (n+1)^128 ≤ 2^26220
  · exact ImplicitJoint.CheckedBand.Row26212.certified theta root tail ⟨(lt_of_not_ge before26212).le,before26220⟩
  by_cases before26228 : (n+1)^128 ≤ 2^26228
  · exact ImplicitJoint.CheckedBand.Row26220.certified theta root tail ⟨(lt_of_not_ge before26220).le,before26228⟩
  exact ImplicitJoint.CheckedBand.Row26228.certified theta root tail ⟨(lt_of_not_ge before26228).le,row.2⟩

#print axioms implicit_through_26236

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26204_26236_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26204 26236 n) : HoldsAt n := by
  by_cases before26212 : (n+1)^128 ≤ 2^26212
  · exact ImplicitJoint.CheckedBand.Row26204.certified_of_mass massBound prefixError ⟨row.1,before26212⟩
  by_cases before26220 : (n+1)^128 ≤ 2^26220
  · exact ImplicitJoint.CheckedBand.Row26212.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26212).le,before26220⟩
  by_cases before26228 : (n+1)^128 ≤ 2^26228
  · exact ImplicitJoint.CheckedBand.Row26220.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26220).le,before26228⟩
  exact ImplicitJoint.CheckedBand.Row26228.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26228).le,row.2⟩

#print axioms implicit_band_26204_26236_of_mass

end OppermannP2.HalfJoint
