import TerminalSpatialReplay.D9TerminalSpatialInput2123

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2123

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 470 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 470 534, anchorWord i = 4022131637 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 534 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 534 598, anchorWord i = 4676655478 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 598 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 598 662, anchorWord i = 3627996940 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 662 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 662 726, anchorWord i = 3468018923 := by decide +kernel

end OppermannP2.D9Terminal.H2123
