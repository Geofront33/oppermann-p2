import TerminalSpatialReplay.D9TerminalSpatialInput2816

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2816

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1052 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1052 1116, anchorWord i = 1797402429 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1116 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1116 1180, anchorWord i = 1780763668 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1180 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1180 1244, anchorWord i = 2920178829 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1244 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1244 1308, anchorWord i = 4427703969 := by decide +kernel

end OppermannP2.D9Terminal.H2816
