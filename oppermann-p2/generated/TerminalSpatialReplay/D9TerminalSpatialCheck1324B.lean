import TerminalSpatialReplay.D9TerminalSpatialInput1324

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1324

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 388 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 388 452, anchorWord i = 8282250365 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 452 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 452 516, anchorWord i = 7187214212 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 516 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 516 580, anchorWord i = 10900861338 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 580 48 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 580 628, anchorWord i = 19839359807 := by decide +kernel

end OppermannP2.D9Terminal.H1324
