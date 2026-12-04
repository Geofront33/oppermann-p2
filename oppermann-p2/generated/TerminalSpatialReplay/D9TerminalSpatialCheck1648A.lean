import TerminalSpatialReplay.D9TerminalSpatialInput1648

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1648

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 166 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 166 230, anchorWord i = 5390025108 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 230 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 230 294, anchorWord i = 6504361367 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 294 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 294 358, anchorWord i = 11197152526 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 358 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 358 422, anchorWord i = 20802701693 := by decide +kernel

end OppermannP2.D9Terminal.H1648
