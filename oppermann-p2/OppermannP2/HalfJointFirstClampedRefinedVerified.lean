import OppermannP2.HalfJointFirstClampedRefinedQuotesAll
import OppermannP2.HalfJointFirstClampedRefinedRow

namespace OppermannP2.HalfJoint.FirstClamped.Refined

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- The first joint row using the verified refined sieve and its checked
half-window arithmetic. -/
theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 13128 n) : HoldsAt n :=
  holdsAt_with_prices theta root row RefinedQuotes.checked_2048_10744

#print axioms certified

end OppermannP2.HalfJoint.FirstClamped.Refined
