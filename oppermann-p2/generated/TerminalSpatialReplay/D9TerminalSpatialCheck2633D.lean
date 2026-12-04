import TerminalSpatialReplay.D9TerminalSpatialInput2633

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2633

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1034 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1034 1098, anchorWord i = 1989374540 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1098 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1098 1162, anchorWord i = 3284884149 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1162 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1162 1226, anchorWord i = 5079100277 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1226 58 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1226 1284, anchorWord i = 11355998213 := by decide +kernel

end OppermannP2.D9Terminal.H2633
