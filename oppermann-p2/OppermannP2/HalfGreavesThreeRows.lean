import OppermannP2.HalfGreavesTwoRows
import OppermannP2.HalfGreavesThirdTotals

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- The first three Greaves rows give both open-half witnesses throughout
their common integer band. -/
theorem three_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^58-1) : HoldsAt n := by
  by_cases first : n ≤ 2^57-1
  · exact two_rows theta root lower first
  · exact Reduced.Third.explicit theta root (by omega) upper

end OppermannP2.HalfGreaves
