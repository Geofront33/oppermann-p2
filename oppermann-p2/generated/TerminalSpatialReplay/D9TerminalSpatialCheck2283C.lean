import TerminalSpatialReplay.D9TerminalSpatialInput2283

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2283

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 742 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 742 806, anchorWord i = 2863955143 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 806 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 806 870, anchorWord i = 1973361878 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 870 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 870 934, anchorWord i = 2427493059 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 934 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 934 998, anchorWord i = 4049695449 := by decide +kernel

end OppermannP2.D9Terminal.H2283
