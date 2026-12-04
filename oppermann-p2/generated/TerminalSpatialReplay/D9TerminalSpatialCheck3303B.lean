import TerminalSpatialReplay.D9TerminalSpatialInput3303

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3303

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 589 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 589 653, anchorWord i = 713260203 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 653 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 653 717, anchorWord i = 946758217 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 717 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 717 781, anchorWord i = 1292372669 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 781 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 781 845, anchorWord i = 1808610549 := by decide +kernel

end OppermannP2.D9Terminal.H3303
