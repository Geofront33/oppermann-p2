import TerminalSpatialReplay.D9TerminalSpatialInput2249

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2249

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 227 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 227 291, anchorWord i = 633536642 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 291 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 291 355, anchorWord i = 569059489 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 355 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 355 419, anchorWord i = 1194437454 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 419 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 419 483, anchorWord i = 1911257696 := by decide +kernel

end OppermannP2.D9Terminal.H2249
