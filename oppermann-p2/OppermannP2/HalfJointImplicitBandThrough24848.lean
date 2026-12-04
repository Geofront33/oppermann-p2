import OppermannP2.HalfJointImplicitBandThrough24688
import OppermannP2.HalfJointImplicitBandRow24688
import OppermannP2.HalfJointImplicitBandRow24728
import OppermannP2.HalfJointImplicitBandRow24768
import OppermannP2.HalfJointImplicitBandRow24808

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24848 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24848 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24688
  · exact implicit_through_24688 theta root tail ⟨row.1,earlier⟩
  by_cases before24728 : (n+1)^128 ≤ 2^24728
  · exact ImplicitJoint.CheckedBand.Row24688.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24728⟩
  by_cases before24768 : (n+1)^128 ≤ 2^24768
  · exact ImplicitJoint.CheckedBand.Row24728.certified theta root tail ⟨(lt_of_not_ge before24728).le,before24768⟩
  by_cases before24808 : (n+1)^128 ≤ 2^24808
  · exact ImplicitJoint.CheckedBand.Row24768.certified theta root tail ⟨(lt_of_not_ge before24768).le,before24808⟩
  exact ImplicitJoint.CheckedBand.Row24808.certified theta root tail ⟨(lt_of_not_ge before24808).le,row.2⟩

#print axioms implicit_through_24848

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_24688_24848_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 24688 24848 n) : HoldsAt n := by
  by_cases before24728 : (n+1)^128 ≤ 2^24728
  · exact ImplicitJoint.CheckedBand.Row24688.certified_of_mass massBound prefixError ⟨row.1,before24728⟩
  by_cases before24768 : (n+1)^128 ≤ 2^24768
  · exact ImplicitJoint.CheckedBand.Row24728.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24728).le,before24768⟩
  by_cases before24808 : (n+1)^128 ≤ 2^24808
  · exact ImplicitJoint.CheckedBand.Row24768.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24768).le,before24808⟩
  exact ImplicitJoint.CheckedBand.Row24808.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24808).le,row.2⟩

#print axioms implicit_band_24688_24848_of_mass

end OppermannP2.HalfJoint
