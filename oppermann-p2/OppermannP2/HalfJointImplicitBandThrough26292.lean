import OppermannP2.HalfJointImplicitBandThrough26276
import OppermannP2.HalfJointImplicitBandRow26276
import OppermannP2.HalfJointImplicitBandRow26280
import OppermannP2.HalfJointImplicitBandRow26284
import OppermannP2.HalfJointImplicitBandRow26288

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26292 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26292 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26276
  · exact implicit_through_26276 theta root tail ⟨row.1,earlier⟩
  by_cases before26280 : (n+1)^128 ≤ 2^26280
  · exact ImplicitJoint.CheckedBand.Row26276.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26280⟩
  by_cases before26284 : (n+1)^128 ≤ 2^26284
  · exact ImplicitJoint.CheckedBand.Row26280.certified theta root tail ⟨(lt_of_not_ge before26280).le,before26284⟩
  by_cases before26288 : (n+1)^128 ≤ 2^26288
  · exact ImplicitJoint.CheckedBand.Row26284.certified theta root tail ⟨(lt_of_not_ge before26284).le,before26288⟩
  exact ImplicitJoint.CheckedBand.Row26288.certified theta root tail ⟨(lt_of_not_ge before26288).le,row.2⟩

#print axioms implicit_through_26292

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26276_26292_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26276 26292 n) : HoldsAt n := by
  by_cases before26280 : (n+1)^128 ≤ 2^26280
  · exact ImplicitJoint.CheckedBand.Row26276.certified_of_mass massBound prefixError ⟨row.1,before26280⟩
  by_cases before26284 : (n+1)^128 ≤ 2^26284
  · exact ImplicitJoint.CheckedBand.Row26280.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26280).le,before26284⟩
  by_cases before26288 : (n+1)^128 ≤ 2^26288
  · exact ImplicitJoint.CheckedBand.Row26284.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26284).le,before26288⟩
  exact ImplicitJoint.CheckedBand.Row26288.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26288).le,row.2⟩

#print axioms implicit_band_26276_26292_of_mass

end OppermannP2.HalfJoint
