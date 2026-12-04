import TerminalSpatialReplay.D9TerminalSpatialInput2093

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2093

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 723 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 723 787, anchorWord i = 2586800423 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 787 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 787 851, anchorWord i = 3149051399 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 851 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 851 915, anchorWord i = 4706125813 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 915 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 915 979, anchorWord i = 8493357964 := by decide +kernel

end OppermannP2.D9Terminal.H2093
