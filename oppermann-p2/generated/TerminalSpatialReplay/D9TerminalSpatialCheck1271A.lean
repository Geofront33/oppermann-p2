import TerminalSpatialReplay.D9TerminalSpatialInput1271

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1271

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 140 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 140 204, anchorWord i = 2461625390 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 204 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 204 268, anchorWord i = 4340896489 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 268 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 268 332, anchorWord i = 5613531924 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 332 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 332 396, anchorWord i = 5355637191 := by decide +kernel

end OppermannP2.D9Terminal.H1271
