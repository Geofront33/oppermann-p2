import TerminalSpatialReplay.D9TerminalSpatialInput1558

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1558

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 157 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 157 221, anchorWord i = 789225669 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 221 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 221 285, anchorWord i = 2008160907 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 285 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 285 349, anchorWord i = 4337905892 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 349 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 349 413, anchorWord i = 7297768559 := by decide +kernel

end OppermannP2.D9Terminal.H1558
