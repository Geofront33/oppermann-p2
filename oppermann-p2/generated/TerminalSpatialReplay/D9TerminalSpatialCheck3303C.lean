import TerminalSpatialReplay.D9TerminalSpatialInput3303

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3303

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 845 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 845 909, anchorWord i = 1943586207 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 909 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 909 973, anchorWord i = 1526102506 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 973 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 973 1037, anchorWord i = 1459965810 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 1037 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 1037 1101, anchorWord i = 1414304312 := by decide +kernel

end OppermannP2.D9Terminal.H3303
