import TerminalSpatialReplay.D9TerminalSpatialInput1407

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1407

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 397 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 397 461, anchorWord i = 13182510055 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 461 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 461 525, anchorWord i = 9016800904 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 525 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 525 589, anchorWord i = 4986949707 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 589 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 589 653, anchorWord i = 17776730776 := by decide +kernel

end OppermannP2.D9Terminal.H1407
