import TerminalSpatialReplay.D9TerminalSpatialInput1515

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1515

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 153 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 153 217, anchorWord i = 1109756045 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 217 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 217 281, anchorWord i = 3119814471 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 281 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 281 345, anchorWord i = 6257863137 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 345 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 345 409, anchorWord i = 10449571859 := by decide +kernel

end OppermannP2.D9Terminal.H1515
