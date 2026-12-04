import TerminalSpatialReplay.D9TerminalSpatialInput1602

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1602

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 417 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 417 481, anchorWord i = 8485694926 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 481 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 481 545, anchorWord i = 6657012982 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 545 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 545 609, anchorWord i = 6319162597 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 609 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 609 673, anchorWord i = 10945522680 := by decide +kernel

end OppermannP2.D9Terminal.H1602
