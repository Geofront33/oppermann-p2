import TerminalSpatialReplay.D9TerminalSpatialInput1536

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1536

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 155 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 155 219, anchorWord i = 954934059 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 219 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 219 283, anchorWord i = 2406599688 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 283 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 283 347, anchorWord i = 5404581609 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 347 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 347 411, anchorWord i = 8743425777 := by decide +kernel

end OppermannP2.D9Terminal.H1536
