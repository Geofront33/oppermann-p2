import TerminalSpatialReplay.D9TerminalSpatialInput2677

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2677

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 270 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 270 334, anchorWord i = 397415069 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 334 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 334 398, anchorWord i = 462854648 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 398 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 398 462, anchorWord i = 588298890 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 462 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 462 526, anchorWord i = 1018989316 := by decide +kernel

end OppermannP2.D9Terminal.H2677
