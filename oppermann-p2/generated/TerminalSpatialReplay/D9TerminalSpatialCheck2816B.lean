import TerminalSpatialReplay.D9TerminalSpatialInput2816

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2816

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 540 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 540 604, anchorWord i = 1253177548 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 604 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 604 668, anchorWord i = 1843339840 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 668 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 668 732, anchorWord i = 2540564310 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 732 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 732 796, anchorWord i = 2556641921 := by decide +kernel

end OppermannP2.D9Terminal.H2816
