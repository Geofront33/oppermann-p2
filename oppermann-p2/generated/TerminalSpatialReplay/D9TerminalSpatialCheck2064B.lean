import TerminalSpatialReplay.D9TerminalSpatialInput2064

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2064

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 464 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 464 528, anchorWord i = 4519789552 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 528 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 528 592, anchorWord i = 4616603850 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 592 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 592 656, anchorWord i = 3800299561 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 656 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 656 720, anchorWord i = 3646446364 := by decide +kernel

end OppermannP2.D9Terminal.H2064
