import TerminalSpatialReplay.D9TerminalSpatialInput3303

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3303

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 333 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 333 397, anchorWord i = 315602145 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 397 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 397 461, anchorWord i = 303631499 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 461 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 461 525, anchorWord i = 279975713 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 525 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 525 589, anchorWord i = 498003761 := by decide +kernel

end OppermannP2.D9Terminal.H3303
