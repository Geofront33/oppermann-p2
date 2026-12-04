import TerminalSpatialReplay.D9TerminalSpatialInput1271

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1271

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 396 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 396 460, anchorWord i = 4858264431 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 460 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 460 524, anchorWord i = 3736088726 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 524 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 524 588, anchorWord i = 10225697722 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 588 9 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 588 597, anchorWord i = 2246219552 := by decide +kernel

end OppermannP2.D9Terminal.H1271
