import TerminalSpatialReplay.D9TerminalSpatialInput2816

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2816

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 284 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 284 348, anchorWord i = 450414596 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 348 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 348 412, anchorWord i = 394408795 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 412 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 412 476, anchorWord i = 541975273 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 476 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 476 540, anchorWord i = 888122812 := by decide +kernel

end OppermannP2.D9Terminal.H2816
