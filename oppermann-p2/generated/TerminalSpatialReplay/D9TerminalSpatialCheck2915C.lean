import TerminalSpatialReplay.D9TerminalSpatialInput2915

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2915

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 806 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 806 870, anchorWord i = 1946630135 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 870 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 870 934, anchorWord i = 1862765268 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 934 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 934 998, anchorWord i = 1797114050 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 998 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 998 1062, anchorWord i = 1380569779 := by decide +kernel

end OppermannP2.D9Terminal.H2915
