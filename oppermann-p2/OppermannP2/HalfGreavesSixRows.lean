import OppermannP2.HalfGreavesFiveRows
import OppermannP2.HalfGreavesSixthTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- Both open-half witnesses on the union of the first six Greaves rows. -/
theorem six_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^61-1) : HoldsAt n := by
  by_cases first : n ≤ 2^60-1
  · exact five_rows theta root lower first
  · exact Reduced.Sixth.explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
