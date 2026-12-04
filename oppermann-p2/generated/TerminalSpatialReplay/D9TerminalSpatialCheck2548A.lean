import TerminalSpatialReplay.D9TerminalSpatialInput2548

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2548

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 257 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 257 321, anchorWord i = 525448842 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 321 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 321 385, anchorWord i = 478792370 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 385 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 385 449, anchorWord i = 720265487 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 449 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 449 513, anchorWord i = 1271077544 := by decide +kernel

end OppermannP2.D9Terminal.H2548
