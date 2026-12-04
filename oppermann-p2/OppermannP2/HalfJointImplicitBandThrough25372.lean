import OppermannP2.HalfJointImplicitBandThrough25260
import OppermannP2.HalfJointImplicitBandRow25260
import OppermannP2.HalfJointImplicitBandRow25288
import OppermannP2.HalfJointImplicitBandRow25316
import OppermannP2.HalfJointImplicitBandRow25344

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25372 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25372 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25260
  · exact implicit_through_25260 theta root tail ⟨row.1,earlier⟩
  by_cases before25288 : (n+1)^128 ≤ 2^25288
  · exact ImplicitJoint.CheckedBand.Row25260.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25288⟩
  by_cases before25316 : (n+1)^128 ≤ 2^25316
  · exact ImplicitJoint.CheckedBand.Row25288.certified theta root tail ⟨(lt_of_not_ge before25288).le,before25316⟩
  by_cases before25344 : (n+1)^128 ≤ 2^25344
  · exact ImplicitJoint.CheckedBand.Row25316.certified theta root tail ⟨(lt_of_not_ge before25316).le,before25344⟩
  exact ImplicitJoint.CheckedBand.Row25344.certified theta root tail ⟨(lt_of_not_ge before25344).le,row.2⟩

#print axioms implicit_through_25372

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25260_25372_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25260 25372 n) : HoldsAt n := by
  by_cases before25288 : (n+1)^128 ≤ 2^25288
  · exact ImplicitJoint.CheckedBand.Row25260.certified_of_mass massBound prefixError ⟨row.1,before25288⟩
  by_cases before25316 : (n+1)^128 ≤ 2^25316
  · exact ImplicitJoint.CheckedBand.Row25288.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25288).le,before25316⟩
  by_cases before25344 : (n+1)^128 ≤ 2^25344
  · exact ImplicitJoint.CheckedBand.Row25316.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25316).le,before25344⟩
  exact ImplicitJoint.CheckedBand.Row25344.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25344).le,row.2⟩

#print axioms implicit_band_25260_25372_of_mass

end OppermannP2.HalfJoint
