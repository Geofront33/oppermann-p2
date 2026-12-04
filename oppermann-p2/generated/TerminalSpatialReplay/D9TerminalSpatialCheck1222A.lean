import TerminalSpatialReplay.D9TerminalSpatialInput1222

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1222

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 134 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 134 198, anchorWord i = 3275534779 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 198 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 198 262, anchorWord i = 4703100114 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 262 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 262 326, anchorWord i = 6551653551 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 326 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 326 390, anchorWord i = 4147301311 := by decide +kernel

end OppermannP2.D9Terminal.H1222
