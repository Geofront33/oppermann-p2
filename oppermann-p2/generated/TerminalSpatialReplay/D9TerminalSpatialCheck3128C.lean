import TerminalSpatialReplay.D9TerminalSpatialInput3128

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3128

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 828 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 828 892, anchorWord i = 2038568595 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 892 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 892 956, anchorWord i = 1702670713 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 956 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 956 1020, anchorWord i = 1586376303 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 1020 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 1020 1084, anchorWord i = 1523083479 := by decide +kernel

end OppermannP2.D9Terminal.H3128
