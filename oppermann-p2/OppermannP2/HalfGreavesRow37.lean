import OppermannP2.HalfGreavesRow37Totals
import OppermannP2.HalfGreavesRow37Column316

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row37 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^91-1 ≤ n) (upper : n ≤ 2^92-1) : HoldsAt n :=
  from_columns through316 theta root lower upper

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
