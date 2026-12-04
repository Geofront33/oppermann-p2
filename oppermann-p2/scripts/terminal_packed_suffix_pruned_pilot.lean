import TerminalPackedPilot.SuffixSecond

namespace OppermannPackedStagePilot

open OppermannP2.HalfTerminalQuadratic
open LegendreP2.FiniteSieve.SimdWords (mix)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

checkPackedPilot% second_pruned second_pruned_checked
  (PackedStage.stepSuffixPruned 6635 10388 (mix 10389 coordinate 0)
    (suffixPair 6635 base) (before.suffix 6635) EvenPilot.secondGroup false 1602 658)

theorem second_pruned_eq : second_pruned=second_suffix := by rfl

#print axioms second_pruned_checked
#print axioms second_pruned_eq

end OppermannPackedStagePilot
