import OppermannP2.HalfJointImplicitBandThrough24848
import OppermannP2.HalfJointImplicitBandRow24848
import OppermannP2.HalfJointImplicitBandRow24888
import OppermannP2.HalfJointImplicitBandRow24924
import OppermannP2.HalfJointImplicitBandRow24960

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24996 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24996 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24848
  · exact implicit_through_24848 theta root tail ⟨row.1,earlier⟩
  by_cases before24888 : (n+1)^128 ≤ 2^24888
  · exact ImplicitJoint.CheckedBand.Row24848.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24888⟩
  by_cases before24924 : (n+1)^128 ≤ 2^24924
  · exact ImplicitJoint.CheckedBand.Row24888.certified theta root tail ⟨(lt_of_not_ge before24888).le,before24924⟩
  by_cases before24960 : (n+1)^128 ≤ 2^24960
  · exact ImplicitJoint.CheckedBand.Row24924.certified theta root tail ⟨(lt_of_not_ge before24924).le,before24960⟩
  exact ImplicitJoint.CheckedBand.Row24960.certified theta root tail ⟨(lt_of_not_ge before24960).le,row.2⟩

#print axioms implicit_through_24996

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_24848_24996_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 24848 24996 n) : HoldsAt n := by
  by_cases before24888 : (n+1)^128 ≤ 2^24888
  · exact ImplicitJoint.CheckedBand.Row24848.certified_of_mass massBound prefixError ⟨row.1,before24888⟩
  by_cases before24924 : (n+1)^128 ≤ 2^24924
  · exact ImplicitJoint.CheckedBand.Row24888.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24888).le,before24924⟩
  by_cases before24960 : (n+1)^128 ≤ 2^24960
  · exact ImplicitJoint.CheckedBand.Row24924.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24924).le,before24960⟩
  exact ImplicitJoint.CheckedBand.Row24960.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24960).le,row.2⟩

#print axioms implicit_band_24848_24996_of_mass

end OppermannP2.HalfJoint
