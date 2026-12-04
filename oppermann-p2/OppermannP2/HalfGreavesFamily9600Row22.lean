import OppermannP2.HalfGreavesFamily9600Margin22
import OppermannP2.HalfGreavesFamily9600Column256

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row22 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^76-1 ≤ n) (upper : n ≤ 2^77-1) : HoldsAt n :=
  R22.from_columns through256 theta root lower upper

end OppermannP2.HalfGreaves.CachedProfile.Family9600
