import TerminalSpatialReplay.D9TerminalSpatialInput2216

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2216

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 479 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 479 543, anchorWord i = 3378087988 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 543 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 543 607, anchorWord i = 4324149208 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 607 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 607 671, anchorWord i = 3336844909 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 671 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 671 735, anchorWord i = 3259640723 := by decide +kernel

end OppermannP2.D9Terminal.H2216
