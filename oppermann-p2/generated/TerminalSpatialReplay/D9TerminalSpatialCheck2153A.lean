import TerminalSpatialReplay.D9TerminalSpatialInput2153

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2153

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 217 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 217 281, anchorWord i = 662443950 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 281 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 281 345, anchorWord i = 690100104 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 345 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 345 409, anchorWord i = 1428225179 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 409 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 409 473, anchorWord i = 2270564453 := by decide +kernel

end OppermannP2.D9Terminal.H2153
