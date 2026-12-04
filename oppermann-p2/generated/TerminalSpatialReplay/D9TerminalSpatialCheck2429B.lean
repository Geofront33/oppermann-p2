import TerminalSpatialReplay.D9TerminalSpatialInput2429

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2429

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 501 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 501 565, anchorWord i = 2225684852 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 565 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 565 629, anchorWord i = 3395769792 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 629 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 629 693, anchorWord i = 3318024608 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 693 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 693 757, anchorWord i = 2778973576 := by decide +kernel

end OppermannP2.D9Terminal.H2429
