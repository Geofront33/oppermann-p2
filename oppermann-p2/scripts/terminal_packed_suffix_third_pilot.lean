import TerminalPackedPilot.PrunedSecond
import TerminalPackedPilot.ThirdFull
import OppermannP2.HalfTerminalQuadraticPackedSuffixChain

namespace OppermannPackedStagePilot

open OppermannP2.HalfTerminalQuadratic
open LegendreP2.FiniteSieve.SimdWords (mix)
open LegendreP2.MarkBuckets (bucket)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem third_pruned_checked :
    PackedStage.stepSuffixPruned 6635 10388 (mix 10389 coordinate 0)
      (suffixPair 6635 base) second_pruned thirdGroup false 1604 660=some (third.suffix 6635) := by
  rfl

noncomputable def suffixFirstCursor : PackedChain.Cursor := ⟨before.suffix 6635,1602,658,false⟩

noncomputable def suffixNextEntry : PackedChain.Entry :=
  ⟨EvenPilot.secondGroup,bucket 1602 1604,second_pruned⟩

noncomputable def suffixLastEntry : PackedChain.Entry := ⟨thirdGroup,bucket 1604 1606,third.suffix 6635⟩

theorem pruned_through1606 :
    PackedChain.Suffix.Checked 6635 10388 (mix 10389 coordinate 0) (suffixPair 6635 base) suffixFirstCursor
      [suffixNextEntry,suffixLastEntry] :=
  ⟨second_pruned_checked,third_pruned_checked,trivial⟩

#print axioms third_pruned_checked
#print axioms pruned_through1606

end OppermannPackedStagePilot
