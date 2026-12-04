import TerminalSpatialReplay.D9TerminalSpatialInput3491

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3491

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1120 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1120 1184, anchorWord i = 1242637742 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1184 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1184 1248, anchorWord i = 1125866028 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1248 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1248 1312, anchorWord i = 792223719 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1312 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1312 1376, anchorWord i = 992029689 := by decide +kernel

end OppermannP2.D9Terminal.H3491
