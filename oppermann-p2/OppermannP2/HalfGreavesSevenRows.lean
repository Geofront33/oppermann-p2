import OppermannP2.HalfGreavesSixRows
import OppermannP2.HalfGreavesSeventhTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- Both open-half witnesses on the union of the first seven Greaves rows. -/
theorem seven_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^62-1) : HoldsAt n := by
  by_cases first : n ≤ 2^61-1
  · exact six_rows theta root lower first
  · exact Reduced.Seventh.explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
