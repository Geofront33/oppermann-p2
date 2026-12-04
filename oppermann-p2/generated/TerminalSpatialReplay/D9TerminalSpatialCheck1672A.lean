import TerminalSpatialReplay.D9TerminalSpatialInput1672

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1672

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 168 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 168 232, anchorWord i = 4269829865 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 232 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 232 296, anchorWord i = 5317741905 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 296 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 296 360, anchorWord i = 9474449590 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 360 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 360 424, anchorWord i = 16686954709 := by decide +kernel

end OppermannP2.D9Terminal.H1672
