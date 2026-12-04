import TerminalSpatialReplay.D9TerminalSpatialInput1883

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1883

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 702 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 702 766, anchorWord i = 3838342165 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 766 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 766 830, anchorWord i = 6221659011 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 830 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 830 894, anchorWord i = 12423623796 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 894 15 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 894 909, anchorWord i = 6382252548 := by decide +kernel

end OppermannP2.D9Terminal.H1883
