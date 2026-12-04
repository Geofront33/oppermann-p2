import TerminalSpatialReplay.D9TerminalSpatialInput1536

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1536

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 411 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 411 475, anchorWord i = 7709316003 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 475 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 475 539, anchorWord i = 6136091568 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 539 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 539 603, anchorWord i = 7636063849 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 603 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 603 667, anchorWord i = 11840055066 := by decide +kernel

end OppermannP2.D9Terminal.H1536
