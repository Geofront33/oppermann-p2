import OppermannP2.HalfGreavesSevenRows
import OppermannP2.HalfGreavesEighthTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- Both open-half witnesses on the union of the first eight Greaves rows. -/
theorem eight_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^63-1) : HoldsAt n := by
  by_cases pref : n ≤ 2^62-1
  · exact seven_rows theta root lower pref
  · exact Reduced.Eighth.explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
