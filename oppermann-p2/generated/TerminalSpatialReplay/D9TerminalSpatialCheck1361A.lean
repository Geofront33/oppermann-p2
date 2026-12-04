import TerminalSpatialReplay.D9TerminalSpatialInput1361

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1361

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 136 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 136 200, anchorWord i = 488457560 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 200 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 200 264, anchorWord i = 1968814942 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 264 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 264 328, anchorWord i = 4035217969 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 328 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 328 392, anchorWord i = 4939651274 := by decide +kernel

end OppermannP2.D9Terminal.H1361
