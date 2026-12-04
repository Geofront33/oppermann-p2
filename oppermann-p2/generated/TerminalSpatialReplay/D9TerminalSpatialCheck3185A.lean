import TerminalSpatialReplay.D9TerminalSpatialInput3185

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3185

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 321 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 321 385, anchorWord i = 331340883 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 385 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 385 449, anchorWord i = 293811654 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 449 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 449 513, anchorWord i = 342923822 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 513 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 513 577, anchorWord i = 579775182 := by decide +kernel

end OppermannP2.D9Terminal.H3185
