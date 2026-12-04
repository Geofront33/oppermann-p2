import OppermannP2.HalfJointImplicitBandThrough24512
import OppermannP2.HalfJointImplicitBandRow24512
import OppermannP2.HalfJointImplicitBandRow24556
import OppermannP2.HalfJointImplicitBandRow24600
import OppermannP2.HalfJointImplicitBandRow24644

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem implicit_through_24688 (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {n : ℕ}
    (row : InFiniteScore 13000 24688 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^24512
  · exact implicit_through_24512 theta root tail ⟨row.1,earlier⟩
  by_cases before24556 : (n+1)^128 ≤ 2^24556
  · exact ImplicitJoint.CheckedBand.Row24512.certified theta root tail ⟨(lt_of_not_ge earlier).le,before24556⟩
  by_cases before24600 : (n+1)^128 ≤ 2^24600
  · exact ImplicitJoint.CheckedBand.Row24556.certified theta root tail ⟨(lt_of_not_ge before24556).le,before24600⟩
  by_cases before24644 : (n+1)^128 ≤ 2^24644
  · exact ImplicitJoint.CheckedBand.Row24600.certified theta root tail ⟨(lt_of_not_ge before24600).le,before24644⟩
  exact ImplicitJoint.CheckedBand.Row24644.certified theta root tail ⟨(lt_of_not_ge before24644).le,row.2⟩

#print axioms implicit_through_24688

open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound)

theorem implicit_band_24512_24688_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 24512 24688 n) : HoldsAt n := by
  by_cases before24556 : (n+1)^128 ≤ 2^24556
  · exact ImplicitJoint.CheckedBand.Row24512.certified_of_mass massBound prefixError ⟨row.1,before24556⟩
  by_cases before24600 : (n+1)^128 ≤ 2^24600
  · exact ImplicitJoint.CheckedBand.Row24556.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24556).le,before24600⟩
  by_cases before24644 : (n+1)^128 ≤ 2^24644
  · exact ImplicitJoint.CheckedBand.Row24600.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24600).le,before24644⟩
  exact ImplicitJoint.CheckedBand.Row24644.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24644).le,row.2⟩

#print axioms implicit_band_24512_24688_of_mass

end OppermannP2.HalfJoint
