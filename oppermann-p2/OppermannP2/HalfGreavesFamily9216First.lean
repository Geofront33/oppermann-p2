import OppermannP2.HalfGreavesFamily9216Column248
import OppermannP2.HalfGreavesFamily9216Transfer

namespace OppermannP2.HalfGreaves.FullExact.Family9216

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row18 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^72-1 ≤ n) (upper : n ≤ 2^73-1) : HoldsAt n :=
  row18_of_columns through248 theta root lower upper

end OppermannP2.HalfGreaves.FullExact.Family9216
