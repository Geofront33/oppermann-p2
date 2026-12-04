import TerminalSpatialReplay.D9TerminalSpatialInput3019

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3019

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1073 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1073 1137, anchorWord i = 1073236732 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1137 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1137 1201, anchorWord i = 1268432220 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1201 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1201 1265, anchorWord i = 1661797926 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1265 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1265 1329, anchorWord i = 2488904497 := by decide +kernel

end OppermannP2.D9Terminal.H3019
