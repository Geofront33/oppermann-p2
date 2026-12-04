import TerminalSpatialReplay.D9TerminalSpatialInput2633

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2633

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 522 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 522 586, anchorWord i = 1586058847 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 586 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 586 650, anchorWord i = 2461357494 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 650 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 650 714, anchorWord i = 3117350519 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 714 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 714 778, anchorWord i = 2480561363 := by decide +kernel

end OppermannP2.D9Terminal.H2633
