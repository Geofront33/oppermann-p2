import OppermannP2.HalfGreavesEightRows
import OppermannP2.HalfGreavesNinthTotals
import OppermannP2.HalfGreavesTenthTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- Both open-half witnesses on the union of the first ten Greaves rows. -/
theorem ten_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^65-1) : HoldsAt n := by
  by_cases pref : n ≤ 2^63-1
  · exact eight_rows theta root lower pref
  · by_cases until9 : n ≤ 2^64-1
    · exact Reduced.Ninth.explicit theta root (by omega) until9
    · exact Reduced.Tenth.explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
