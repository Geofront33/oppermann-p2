import TerminalPackedPilot.Second
import OppermannP2.HalfTerminalQuadraticPackedSuffixStep

namespace OppermannPackedStagePilot

open OppermannP2.HalfTerminalQuadratic LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords (mix)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

checkPackedPilot% second_suffix second_suffix_checked
  (PackedStage.stepSuffix 6635 10388 (mix 10389 coordinate 0)
    (suffixPair 6635 base) (before.suffix 6635) EvenPilot.secondGroup false 1602 658)

theorem second_suffix_exact : second_suffix=second.suffix 6635 := by rfl

#print axioms second_suffix_checked
#print axioms second_suffix_exact

end OppermannPackedStagePilot
