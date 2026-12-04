import OppermannP2.HalfJointImplicitBandThrough26260
import OppermannP2.HalfJointImplicitBandRow26260
import OppermannP2.HalfJointImplicitBandRow26264
import OppermannP2.HalfJointImplicitBandRow26268
import OppermannP2.HalfJointImplicitBandRow26272

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26276 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26276 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26260
  · exact implicit_through_26260 theta root tail ⟨row.1,earlier⟩
  by_cases before26264 : (n+1)^128 ≤ 2^26264
  · exact ImplicitJoint.CheckedBand.Row26260.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26264⟩
  by_cases before26268 : (n+1)^128 ≤ 2^26268
  · exact ImplicitJoint.CheckedBand.Row26264.certified theta root tail ⟨(lt_of_not_ge before26264).le,before26268⟩
  by_cases before26272 : (n+1)^128 ≤ 2^26272
  · exact ImplicitJoint.CheckedBand.Row26268.certified theta root tail ⟨(lt_of_not_ge before26268).le,before26272⟩
  exact ImplicitJoint.CheckedBand.Row26272.certified theta root tail ⟨(lt_of_not_ge before26272).le,row.2⟩

#print axioms implicit_through_26276

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26260_26276_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26260 26276 n) : HoldsAt n := by
  by_cases before26264 : (n+1)^128 ≤ 2^26264
  · exact ImplicitJoint.CheckedBand.Row26260.certified_of_mass massBound prefixError ⟨row.1,before26264⟩
  by_cases before26268 : (n+1)^128 ≤ 2^26268
  · exact ImplicitJoint.CheckedBand.Row26264.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26264).le,before26268⟩
  by_cases before26272 : (n+1)^128 ≤ 2^26272
  · exact ImplicitJoint.CheckedBand.Row26268.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26268).le,before26272⟩
  exact ImplicitJoint.CheckedBand.Row26272.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26272).le,row.2⟩

#print axioms implicit_band_26260_26276_of_mass

end OppermannP2.HalfJoint
