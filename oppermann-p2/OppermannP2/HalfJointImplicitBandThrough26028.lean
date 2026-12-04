import OppermannP2.HalfJointImplicitBandThrough25980
import OppermannP2.HalfJointImplicitBandRow25980
import OppermannP2.HalfJointImplicitBandRow25992
import OppermannP2.HalfJointImplicitBandRow26004
import OppermannP2.HalfJointImplicitBandRow26016

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_26028 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 26028 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^25980
  · exact implicit_through_25980 theta root tail ⟨row.1,earlier⟩
  by_cases before25992 : (n+1)^128 ≤ 2^25992
  · exact ImplicitJoint.CheckedBand.Row25980.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25992⟩
  by_cases before26004 : (n+1)^128 ≤ 2^26004
  · exact ImplicitJoint.CheckedBand.Row25992.certified theta root tail ⟨(lt_of_not_ge before25992).le,before26004⟩
  by_cases before26016 : (n+1)^128 ≤ 2^26016
  · exact ImplicitJoint.CheckedBand.Row26004.certified theta root tail ⟨(lt_of_not_ge before26004).le,before26016⟩
  exact ImplicitJoint.CheckedBand.Row26016.certified theta root tail ⟨(lt_of_not_ge before26016).le,row.2⟩

#print axioms implicit_through_26028

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_25980_26028_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 25980 26028 n) : HoldsAt n := by
  by_cases before25992 : (n+1)^128 ≤ 2^25992
  · exact ImplicitJoint.CheckedBand.Row25980.certified_of_mass massBound prefixError ⟨row.1,before25992⟩
  by_cases before26004 : (n+1)^128 ≤ 2^26004
  · exact ImplicitJoint.CheckedBand.Row25992.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25992).le,before26004⟩
  by_cases before26016 : (n+1)^128 ≤ 2^26016
  · exact ImplicitJoint.CheckedBand.Row26004.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26004).le,before26016⟩
  exact ImplicitJoint.CheckedBand.Row26016.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before26016).le,row.2⟩

#print axioms implicit_band_25980_26028_of_mass

end OppermannP2.HalfJoint
