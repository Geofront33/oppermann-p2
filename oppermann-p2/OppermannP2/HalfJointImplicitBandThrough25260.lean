import OppermannP2.HalfJointImplicitBandThrough25132
import OppermannP2.HalfJointImplicitBandRow25132
import OppermannP2.HalfJointImplicitBandRow25164
import OppermannP2.HalfJointImplicitBandRow25196
import OppermannP2.HalfJointImplicitBandRow25228

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25260 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25260 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25132
  · exact implicit_through_25132 theta root tail ⟨row.1,earlier⟩
  by_cases before25164 : (n+1)^128 ≤ 2^25164
  · exact ImplicitJoint.CheckedBand.Row25132.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25164⟩
  by_cases before25196 : (n+1)^128 ≤ 2^25196
  · exact ImplicitJoint.CheckedBand.Row25164.certified theta root tail ⟨(lt_of_not_ge before25164).le,before25196⟩
  by_cases before25228 : (n+1)^128 ≤ 2^25228
  · exact ImplicitJoint.CheckedBand.Row25196.certified theta root tail ⟨(lt_of_not_ge before25196).le,before25228⟩
  exact ImplicitJoint.CheckedBand.Row25228.certified theta root tail ⟨(lt_of_not_ge before25228).le,row.2⟩

#print axioms implicit_through_25260

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25132_25260_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25132 25260 n) : HoldsAt n := by
  by_cases before25164 : (n+1)^128 ≤ 2^25164
  · exact ImplicitJoint.CheckedBand.Row25132.certified_of_mass massBound prefixError ⟨row.1,before25164⟩
  by_cases before25196 : (n+1)^128 ≤ 2^25196
  · exact ImplicitJoint.CheckedBand.Row25164.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25164).le,before25196⟩
  by_cases before25228 : (n+1)^128 ≤ 2^25228
  · exact ImplicitJoint.CheckedBand.Row25196.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25196).le,before25228⟩
  exact ImplicitJoint.CheckedBand.Row25228.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25228).le,row.2⟩

#print axioms implicit_band_25132_25260_of_mass

end OppermannP2.HalfJoint
