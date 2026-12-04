import OppermannP2.HalfGreavesTenRows
import OppermannP2.HalfGreavesEleventhTotals
import OppermannP2.HalfGreavesTwelfthTotals
import OppermannP2.HalfGreavesThirteenthTotals
import OppermannP2.HalfGreavesFourteenthTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- Both open-half witnesses on the union of the first fourteen Greaves rows. -/
theorem fourteen_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^69-1) : HoldsAt n := by
  by_cases pref : n ≤ 2^65-1
  · exact ten_rows theta root lower pref
  · by_cases until11 : n ≤ 2^66-1
    · exact Reduced.Eleventh.explicit theta root (by omega) until11
    by_cases until12 : n ≤ 2^67-1
    · exact Reduced.Twelfth.explicit theta root (by omega) until12
    by_cases until13 : n ≤ 2^68-1
    · exact Reduced.Thirteenth.explicit theta root (by omega) until13
    · exact Reduced.Fourteenth.explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
