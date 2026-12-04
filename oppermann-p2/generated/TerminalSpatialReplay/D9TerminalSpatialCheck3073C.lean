import TerminalSpatialReplay.D9TerminalSpatialInput3073

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3073

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 822 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 822 886, anchorWord i = 1915512357 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 886 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 886 950, anchorWord i = 1739062682 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 950 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 950 1014, anchorWord i = 1614522917 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 1014 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 1014 1078, anchorWord i = 1574369891 := by decide +kernel

end OppermannP2.D9Terminal.H3073
