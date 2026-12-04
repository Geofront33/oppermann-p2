import TerminalSpatialReplay.D9TerminalSpatialInput1982

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1982

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 712 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 712 776, anchorWord i = 3284377006 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 776 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 776 840, anchorWord i = 4054990617 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 840 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 840 904, anchorWord i = 7308561581 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 904 54 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 904 958, anchorWord i = 14105960019 := by decide +kernel

end OppermannP2.D9Terminal.H1982
