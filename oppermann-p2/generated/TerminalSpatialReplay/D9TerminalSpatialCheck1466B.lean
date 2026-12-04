import TerminalSpatialReplay.D9TerminalSpatialInput1466

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1466

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 402 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 402 466, anchorWord i = 10027705302 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 466 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 466 530, anchorWord i = 9504675733 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 530 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 530 594, anchorWord i = 6285590571 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 594 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 594 658, anchorWord i = 19354469660 := by decide +kernel

end OppermannP2.D9Terminal.H1466
