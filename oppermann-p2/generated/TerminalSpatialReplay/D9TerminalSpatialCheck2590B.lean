import TerminalSpatialReplay.D9TerminalSpatialInput2590

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2590

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 517 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 517 581, anchorWord i = 1728524829 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 581 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 581 645, anchorWord i = 2638399485 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 645 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 645 709, anchorWord i = 3133651989 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 709 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 709 773, anchorWord i = 2504126764 := by decide +kernel

end OppermannP2.D9Terminal.H2590
