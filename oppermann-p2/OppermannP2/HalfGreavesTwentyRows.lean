import OppermannP2.HalfGreavesSeventeenRows
import OppermannP2.HalfGreavesFamily9216Final

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open FullExact.Family9216 (row18 row19 row20)

/-- Both open-half witnesses on the union of the first twenty Greaves rows. -/
theorem twenty_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^75-1) : HoldsAt n := by
  by_cases earlier : n ≤ 2^72-1
  · exact seventeen_rows theta root lower earlier
  by_cases through18 : n ≤ 2^73-1
  · exact row18 theta root (by omega) through18
  by_cases through19 : n ≤ 2^74-1
  · exact row19 theta root (by omega) through19
  · exact row20 theta root (by omega) upper

end OppermannP2.HalfGreaves
