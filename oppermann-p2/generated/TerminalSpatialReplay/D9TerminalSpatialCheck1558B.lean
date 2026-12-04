import TerminalSpatialReplay.D9TerminalSpatialInput1558

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1558

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 413 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 413 477, anchorWord i = 7753539181 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 477 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 477 541, anchorWord i = 6211736749 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 541 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 541 605, anchorWord i = 7613341238 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 605 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 605 669, anchorWord i = 13129061048 := by decide +kernel

end OppermannP2.D9Terminal.H1558
