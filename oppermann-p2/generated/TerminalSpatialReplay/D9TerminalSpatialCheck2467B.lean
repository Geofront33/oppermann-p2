import TerminalSpatialReplay.D9TerminalSpatialInput2467

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2467

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 505 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 505 569, anchorWord i = 2079595356 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 569 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 569 633, anchorWord i = 3169148315 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 633 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 633 697, anchorWord i = 3315928500 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 697 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 697 761, anchorWord i = 2703339203 := by decide +kernel

end OppermannP2.D9Terminal.H2467
