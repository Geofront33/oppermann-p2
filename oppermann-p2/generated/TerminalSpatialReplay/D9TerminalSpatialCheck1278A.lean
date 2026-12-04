import TerminalSpatialReplay.D9TerminalSpatialInput1278

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1278

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 141 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 141 205, anchorWord i = 2241130571 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 205 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 205 269, anchorWord i = 3233702404 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 269 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 269 333, anchorWord i = 5154000548 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 333 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 333 397, anchorWord i = 5671317738 := by decide +kernel

end OppermannP2.D9Terminal.H1278
