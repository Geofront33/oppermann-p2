import OppermannP2.HalfJointImplicitBandThrough26292
import OppermannP2.HalfJointImplicitBandRow26292
import OppermannP2.HalfJointImplicitBandRow26296
import OppermannP2.HalfJointImplicitBandRow26300
import OppermannP2.HalfJointImplicitBandRow26304

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26308 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26308 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26292
  · exact implicit_through_26292 theta root tail ⟨row.1,earlier⟩
  by_cases before26296 : (n+1)^128 ≤ 2^26296
  · exact ImplicitJoint.CheckedBand.Row26292.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26296⟩
  by_cases before26300 : (n+1)^128 ≤ 2^26300
  · exact ImplicitJoint.CheckedBand.Row26296.certified theta root tail ⟨(lt_of_not_ge before26296).le,before26300⟩
  by_cases before26304 : (n+1)^128 ≤ 2^26304
  · exact ImplicitJoint.CheckedBand.Row26300.certified theta root tail ⟨(lt_of_not_ge before26300).le,before26304⟩
  exact ImplicitJoint.CheckedBand.Row26304.certified theta root tail ⟨(lt_of_not_ge before26304).le,row.2⟩

#print axioms implicit_through_26308

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26292_26308_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26292 26308 n) : HoldsAt n := by
  by_cases before26296 : (n+1)^128 ≤ 2^26296
  · exact ImplicitJoint.CheckedBand.Row26292.certified_of_mass massBound prefixError ⟨row.1,before26296⟩
  by_cases before26300 : (n+1)^128 ≤ 2^26300
  · exact ImplicitJoint.CheckedBand.Row26296.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26296).le,before26300⟩
  by_cases before26304 : (n+1)^128 ≤ 2^26304
  · exact ImplicitJoint.CheckedBand.Row26300.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26300).le,before26304⟩
  exact ImplicitJoint.CheckedBand.Row26304.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26304).le,row.2⟩

#print axioms implicit_band_26292_26308_of_mass

end OppermannP2.HalfJoint
