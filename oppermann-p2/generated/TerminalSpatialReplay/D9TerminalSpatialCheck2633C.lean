import TerminalSpatialReplay.D9TerminalSpatialInput2633

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2633

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 778 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 778 842, anchorWord i = 2274879881 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 842 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 842 906, anchorWord i = 2214597903 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 906 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 906 970, anchorWord i = 1632816356 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 970 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 970 1034, anchorWord i = 1988201194 := by decide +kernel

end OppermannP2.D9Terminal.H2633
