import OppermannP2.HalfGreavesFamily9600Margin36
import OppermannP2.HalfGreavesFamily9600Column312

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row36 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^90-1 ≤ n) (upper : n ≤ 2^91-1) : HoldsAt n :=
  R36.from_columns through312 theta root lower upper

end OppermannP2.HalfGreaves.CachedProfile.Family9600
