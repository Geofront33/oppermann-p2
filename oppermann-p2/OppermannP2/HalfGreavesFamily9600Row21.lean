import OppermannP2.HalfGreavesFamily9600Margin21
import OppermannP2.HalfGreavesFamily9600Column252

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row21 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^75-1 ≤ n) (upper : n ≤ 2^76-1) : HoldsAt n :=
  R21.from_columns through252 theta root lower upper

end OppermannP2.HalfGreaves.CachedProfile.Family9600
