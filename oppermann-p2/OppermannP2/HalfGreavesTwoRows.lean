import OppermannP2.HalfGreavesPilotTotals
import OppermannP2.HalfGreavesSecondTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- The two adjacent checked initial Greaves rows in the original integer
parameter. Both endpoints belong to the interval. -/
theorem two_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^57-1) : HoldsAt n := by
  by_cases first : n ≤ 2^56-1
  · exact Pilot.first_explicit theta root lower first
  · exact Reduced.Second.second_explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
