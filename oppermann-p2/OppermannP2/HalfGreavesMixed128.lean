import OppermannP2.HalfGreavesMixedRow38
import OppermannP2.HalfGreavesMixedRow39
import OppermannP2.HalfGreavesMixedRow40
import OppermannP2.HalfGreavesMixedRow41
import OppermannP2.HalfGreavesMixedRow42
import OppermannP2.HalfGreavesMixedRow43

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem holds (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (score : InFiniteScore 11776 12544 n) : HoldsAt n := by
  apply score_chain (width:=128) (size:=6) (by decide) score
  intro i hi lane
  interval_cases i
  · exact MixedRow38.holds theta root lane
  · exact MixedRow39.holds theta root lane
  · exact MixedRow40.holds theta root lane
  · exact MixedRow41.holds theta root lane
  · exact MixedRow42.holds theta root lane
  · exact MixedRow43.holds theta root lane

end OppermannP2.HalfGreaves.MixedFamily.Family128
