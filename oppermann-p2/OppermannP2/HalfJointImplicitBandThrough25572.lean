import OppermannP2.HalfJointImplicitBandThrough25476
import OppermannP2.HalfJointImplicitBandRow25476
import OppermannP2.HalfJointImplicitBandRow25500
import OppermannP2.HalfJointImplicitBandRow25524
import OppermannP2.HalfJointImplicitBandRow25548

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25572 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25572 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25476
  · exact implicit_through_25476 theta root tail ⟨row.1,earlier⟩
  by_cases before25500 : (n+1)^128 ≤ 2^25500
  · exact ImplicitJoint.CheckedBand.Row25476.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25500⟩
  by_cases before25524 : (n+1)^128 ≤ 2^25524
  · exact ImplicitJoint.CheckedBand.Row25500.certified theta root tail ⟨(lt_of_not_ge before25500).le,before25524⟩
  by_cases before25548 : (n+1)^128 ≤ 2^25548
  · exact ImplicitJoint.CheckedBand.Row25524.certified theta root tail ⟨(lt_of_not_ge before25524).le,before25548⟩
  exact ImplicitJoint.CheckedBand.Row25548.certified theta root tail ⟨(lt_of_not_ge before25548).le,row.2⟩

#print axioms implicit_through_25572

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25476_25572_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25476 25572 n) : HoldsAt n := by
  by_cases before25500 : (n+1)^128 ≤ 2^25500
  · exact ImplicitJoint.CheckedBand.Row25476.certified_of_mass massBound prefixError ⟨row.1,before25500⟩
  by_cases before25524 : (n+1)^128 ≤ 2^25524
  · exact ImplicitJoint.CheckedBand.Row25500.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25500).le,before25524⟩
  by_cases before25548 : (n+1)^128 ≤ 2^25548
  · exact ImplicitJoint.CheckedBand.Row25524.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25524).le,before25548⟩
  exact ImplicitJoint.CheckedBand.Row25548.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25548).le,row.2⟩

#print axioms implicit_band_25476_25572_of_mass

end OppermannP2.HalfJoint
