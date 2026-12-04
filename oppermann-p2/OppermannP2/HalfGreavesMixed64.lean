import OppermannP2.HalfGreavesMixedRow44
import OppermannP2.HalfGreavesMixedRow45
import OppermannP2.HalfGreavesMixedRow46
import OppermannP2.HalfGreavesMixedRow47
import OppermannP2.HalfGreavesMixedRow48
import OppermannP2.HalfGreavesMixedRow49
import OppermannP2.HalfGreavesMixedRow50
import OppermannP2.HalfGreavesMixedRow51

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem holds (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (score : InFiniteScore 12544 13056 n) : HoldsAt n := by
  apply score_chain (width:=64) (size:=8) (by decide) score
  intro i hi lane
  interval_cases i
  · exact MixedRow44.holds theta root lane
  · exact MixedRow45.holds theta root lane
  · exact MixedRow46.holds theta root lane
  · exact MixedRow47.holds theta root lane
  · exact MixedRow48.holds theta root lane
  · exact MixedRow49.holds theta root lane
  · exact MixedRow50.holds theta root lane
  · exact MixedRow51.holds theta root lane

end OppermannP2.HalfGreaves.MixedFamily.Family64
