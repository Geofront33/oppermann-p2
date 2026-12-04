import OppermannP2.HalfJointImplicitBandThrough24996
import OppermannP2.HalfJointImplicitBandRow24996
import OppermannP2.HalfJointImplicitBandRow25032
import OppermannP2.HalfJointImplicitBandRow25068
import OppermannP2.HalfJointImplicitBandRow25100

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_25132 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 25132 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24996
  · exact implicit_through_24996 theta root tail ⟨row.1,earlier⟩
  by_cases before25032 : (n+1)^128 ≤ 2^25032
  · exact ImplicitJoint.CheckedBand.Row24996.certified theta root tail ⟨(lt_of_not_ge earlier).le,before25032⟩
  by_cases before25068 : (n+1)^128 ≤ 2^25068
  · exact ImplicitJoint.CheckedBand.Row25032.certified theta root tail ⟨(lt_of_not_ge before25032).le,before25068⟩
  by_cases before25100 : (n+1)^128 ≤ 2^25100
  · exact ImplicitJoint.CheckedBand.Row25068.certified theta root tail ⟨(lt_of_not_ge before25068).le,before25100⟩
  exact ImplicitJoint.CheckedBand.Row25100.certified theta root tail ⟨(lt_of_not_ge before25100).le,row.2⟩

#print axioms implicit_through_25132

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_24996_25132_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 24996 25132 n) : HoldsAt n := by
  by_cases before25032 : (n+1)^128 ≤ 2^25032
  · exact ImplicitJoint.CheckedBand.Row24996.certified_of_mass massBound prefixError ⟨row.1,before25032⟩
  by_cases before25068 : (n+1)^128 ≤ 2^25068
  · exact ImplicitJoint.CheckedBand.Row25032.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25032).le,before25068⟩
  by_cases before25100 : (n+1)^128 ≤ 2^25100
  · exact ImplicitJoint.CheckedBand.Row25068.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25068).le,before25100⟩
  exact ImplicitJoint.CheckedBand.Row25100.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before25100).le,row.2⟩

#print axioms implicit_band_24996_25132_of_mass

end OppermannP2.HalfJoint
