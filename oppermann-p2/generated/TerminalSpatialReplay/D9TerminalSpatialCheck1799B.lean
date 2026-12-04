import TerminalSpatialReplay.D9TerminalSpatialInput1799

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1799

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 437 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 437 501, anchorWord i = 9870049265 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 501 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 501 565, anchorWord i = 9072201224 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 565 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 565 629, anchorWord i = 8036988111 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 629 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 629 693, anchorWord i = 5882504114 := by decide +kernel

end OppermannP2.D9Terminal.H1799
