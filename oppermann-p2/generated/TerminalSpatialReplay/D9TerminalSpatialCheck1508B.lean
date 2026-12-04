import TerminalSpatialReplay.D9TerminalSpatialInput1508

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1508

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 407 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 407 471, anchorWord i = 7594392275 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 471 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 471 535, anchorWord i = 6551444214 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 535 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 535 599, anchorWord i = 8101363635 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 599 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 599 663, anchorWord i = 14746477670 := by decide +kernel

end OppermannP2.D9Terminal.H1508
