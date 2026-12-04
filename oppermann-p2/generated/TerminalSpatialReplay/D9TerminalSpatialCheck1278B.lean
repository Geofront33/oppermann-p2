import TerminalSpatialReplay.D9TerminalSpatialInput1278

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1278

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 397 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 397 461, anchorWord i = 5287402967 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 461 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 461 525, anchorWord i = 3280056164 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 525 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 525 589, anchorWord i = 9453213304 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 589 10 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 589 599, anchorWord i = 3079677546 := by decide +kernel

end OppermannP2.D9Terminal.H1278
