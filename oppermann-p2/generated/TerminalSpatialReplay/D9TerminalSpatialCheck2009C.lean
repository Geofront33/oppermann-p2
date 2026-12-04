import TerminalSpatialReplay.D9TerminalSpatialInput2009

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2009

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 715 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 715 779, anchorWord i = 3043714810 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 779 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 779 843, anchorWord i = 3624053987 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 843 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 843 907, anchorWord i = 6489958379 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 907 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 907 971, anchorWord i = 15497459406 := by decide +kernel

end OppermannP2.D9Terminal.H2009
