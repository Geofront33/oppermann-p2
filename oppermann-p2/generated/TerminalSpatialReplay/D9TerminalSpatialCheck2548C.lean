import TerminalSpatialReplay.D9TerminalSpatialInput2548

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2548

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 769 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 769 833, anchorWord i = 2467978291 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 833 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 833 897, anchorWord i = 2316873616 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 897 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 897 961, anchorWord i = 1512957526 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 961 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 961 1025, anchorWord i = 1820043317 := by decide +kernel

end OppermannP2.D9Terminal.H2548
