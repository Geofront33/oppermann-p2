import OppermannP2.HalfGreavesFamily9600Margin31
import OppermannP2.HalfGreavesFamily9600Column292

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row31 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^85-1 ≤ n) (upper : n ≤ 2^86-1) : HoldsAt n :=
  R31.from_columns through292 theta root lower upper

end OppermannP2.HalfGreaves.CachedProfile.Family9600
