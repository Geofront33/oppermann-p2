import TerminalSpatialReplay.D9TerminalSpatialInput1371

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1371

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 137 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 137 201, anchorWord i = 3395970999 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 201 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 201 265, anchorWord i = 2778123894 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 265 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 265 329, anchorWord i = 5523777842 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 329 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 329 393, anchorWord i = 10154153524 := by decide +kernel

end OppermannP2.D9Terminal.H1371
