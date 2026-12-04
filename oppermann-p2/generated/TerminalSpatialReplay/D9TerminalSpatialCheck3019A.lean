import TerminalSpatialReplay.D9TerminalSpatialInput3019

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3019

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 305 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 305 369, anchorWord i = 321359541 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 369 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 369 433, anchorWord i = 378924130 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 433 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 433 497, anchorWord i = 368446412 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 497 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 497 561, anchorWord i = 684370231 := by decide +kernel

end OppermannP2.D9Terminal.H3019
