import OppermannP2.HalfGreavesThreeRows
import OppermannP2.HalfGreavesFourthTotals
import OppermannP2.HalfGreavesFifthTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- Both open-half witnesses on the union of the first five Greaves rows. -/
theorem five_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^60-1) : HoldsAt n := by
  by_cases first : n ≤ 2^58-1
  · exact three_rows theta root lower first
  by_cases fourth : n ≤ 2^59-1
  · exact Reduced.Fourth.explicit theta root (by omega) fourth
  · exact Reduced.Fifth.explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
