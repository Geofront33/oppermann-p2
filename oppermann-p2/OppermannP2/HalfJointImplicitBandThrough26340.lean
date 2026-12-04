import OppermannP2.HalfJointImplicitBandThrough26324
import OppermannP2.HalfJointImplicitBandRow26324
import OppermannP2.HalfJointImplicitBandRow26328
import OppermannP2.HalfJointImplicitBandRow26332
import OppermannP2.HalfJointImplicitBandRow26336

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26340 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26340 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^26324
  · exact implicit_through_26324 theta root tail ⟨row.1,earlier⟩
  by_cases before26328 : (n+1)^128 ≤ 2^26328
  · exact ImplicitJoint.CheckedBand.Row26324.certified theta root tail ⟨(lt_of_not_ge earlier).le,before26328⟩
  by_cases before26332 : (n+1)^128 ≤ 2^26332
  · exact ImplicitJoint.CheckedBand.Row26328.certified theta root tail ⟨(lt_of_not_ge before26328).le,before26332⟩
  by_cases before26336 : (n+1)^128 ≤ 2^26336
  · exact ImplicitJoint.CheckedBand.Row26332.certified theta root tail ⟨(lt_of_not_ge before26332).le,before26336⟩
  exact ImplicitJoint.CheckedBand.Row26336.certified theta root tail ⟨(lt_of_not_ge before26336).le,row.2⟩

#print axioms implicit_through_26340

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_26324_26340_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 26324 26340 n) : HoldsAt n := by
  by_cases before26328 : (n+1)^128 ≤ 2^26328
  · exact ImplicitJoint.CheckedBand.Row26324.certified_of_mass massBound prefixError ⟨row.1,before26328⟩
  by_cases before26332 : (n+1)^128 ≤ 2^26332
  · exact ImplicitJoint.CheckedBand.Row26328.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26328).le,before26332⟩
  by_cases before26336 : (n+1)^128 ≤ 2^26336
  · exact ImplicitJoint.CheckedBand.Row26332.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26332).le,before26336⟩
  exact ImplicitJoint.CheckedBand.Row26336.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26336).le,row.2⟩

#print axioms implicit_band_26324_26340_of_mass

end OppermannP2.HalfJoint
