import TerminalSpatialReplay.D9TerminalSpatialInput1217

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1217

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 133 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 133 197, anchorWord i = 3256522822 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 197 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 197 261, anchorWord i = 4076649287 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 261 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 261 325, anchorWord i = 7455407371 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 325 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 325 389, anchorWord i = 5815122393 := by decide +kernel

end OppermannP2.D9Terminal.H1217
