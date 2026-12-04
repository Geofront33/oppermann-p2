import TerminalSpatialReplay.D9TerminalSpatialInput1426

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1426

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 143 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 143 207, anchorWord i = 2513311500 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 207 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 207 271, anchorWord i = 2894461623 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 271 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 271 335, anchorWord i = 8090402728 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 335 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 335 399, anchorWord i = 15067246712 := by decide +kernel

end OppermannP2.D9Terminal.H1426
