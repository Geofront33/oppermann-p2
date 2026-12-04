import TerminalSpatialReplay.D9TerminalSpatialInput1247

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1247

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 136 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 136 200, anchorWord i = 3079583196 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 200 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 200 264, anchorWord i = 3940566969 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 264 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 264 328, anchorWord i = 5671769688 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 328 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 328 392, anchorWord i = 5991732956 := by decide +kernel

end OppermannP2.D9Terminal.H1247
