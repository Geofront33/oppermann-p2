import TerminalSpatialReplay.D9TerminalSpatialInput3491

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3491

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 352 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 352 416, anchorWord i = 270193261 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 416 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 416 480, anchorWord i = 279323427 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 480 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 480 544, anchorWord i = 284650978 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 544 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 544 608, anchorWord i = 396926321 := by decide +kernel

end OppermannP2.D9Terminal.H3491
