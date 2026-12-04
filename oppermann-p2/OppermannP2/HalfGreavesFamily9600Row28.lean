import OppermannP2.HalfGreavesFamily9600Margin28
import OppermannP2.HalfGreavesFamily9600Column280

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row28 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^82-1 ≤ n) (upper : n ≤ 2^83-1) : HoldsAt n :=
  R28.from_columns through280 theta root lower upper

end OppermannP2.HalfGreaves.CachedProfile.Family9600
