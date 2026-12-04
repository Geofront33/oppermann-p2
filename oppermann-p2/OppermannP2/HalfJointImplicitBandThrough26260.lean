import OppermannP2.HalfJointImplicitBandThrough26236
import OppermannP2.HalfJointImplicitBandRow26236
import OppermannP2.HalfJointImplicitBandRow26244
import OppermannP2.HalfJointImplicitBandRow26252
import OppermannP2.HalfJointImplicitBandRow26256

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26260 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26260 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26236
  · exact implicit_through_26236 theta root tail ⟨row.1,earlier⟩
  by_cases before26244 : (n+1)^128 ≤ 2^26244
  · exact ImplicitJoint.CheckedBand.Row26236.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26244⟩
  by_cases before26252 : (n+1)^128 ≤ 2^26252
  · exact ImplicitJoint.CheckedBand.Row26244.certified theta root tail ⟨(lt_of_not_ge before26244).le,before26252⟩
  by_cases before26256 : (n+1)^128 ≤ 2^26256
  · exact ImplicitJoint.CheckedBand.Row26252.certified theta root tail ⟨(lt_of_not_ge before26252).le,before26256⟩
  exact ImplicitJoint.CheckedBand.Row26256.certified theta root tail ⟨(lt_of_not_ge before26256).le,row.2⟩

#print axioms implicit_through_26260

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26236_26260_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26236 26260 n) : HoldsAt n := by
  by_cases before26244 : (n+1)^128 ≤ 2^26244
  · exact ImplicitJoint.CheckedBand.Row26236.certified_of_mass massBound prefixError ⟨row.1,before26244⟩
  by_cases before26252 : (n+1)^128 ≤ 2^26252
  · exact ImplicitJoint.CheckedBand.Row26244.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26244).le,before26252⟩
  by_cases before26256 : (n+1)^128 ≤ 2^26256
  · exact ImplicitJoint.CheckedBand.Row26252.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26252).le,before26256⟩
  exact ImplicitJoint.CheckedBand.Row26256.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26256).le,row.2⟩

#print axioms implicit_band_26236_26260_of_mass

end OppermannP2.HalfJoint
