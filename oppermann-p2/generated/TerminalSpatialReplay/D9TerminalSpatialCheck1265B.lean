import TerminalSpatialReplay.D9TerminalSpatialInput1265

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1265

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 396 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 396 460, anchorWord i = 3979974511 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 460 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 460 524, anchorWord i = 3967214174 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 524 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 524 588, anchorWord i = 10533118910 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 588 6 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 588 594, anchorWord i = 2125452318 := by decide +kernel

end OppermannP2.D9Terminal.H1265
