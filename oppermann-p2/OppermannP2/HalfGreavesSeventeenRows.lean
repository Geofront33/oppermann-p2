import OppermannP2.HalfGreavesFourteenRows
import OppermannP2.HalfGreavesFifteenthTotals
import OppermannP2.HalfGreavesSixteenthTotals
import OppermannP2.HalfGreavesSeventeenthTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- Both open-half witnesses on the union of the first seventeen Greaves rows. -/
theorem seventeen_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^72-1) : HoldsAt n := by
  by_cases pref : n ≤ 2^69-1
  · exact fourteen_rows theta root lower pref
  · by_cases until15 : n ≤ 2^70-1
    · exact Reduced.Fifteenth.explicit theta root (by omega) until15
    by_cases until16 : n ≤ 2^71-1
    · exact Reduced.Sixteenth.explicit theta root (by omega) until16
    · exact Reduced.Seventeenth.explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
