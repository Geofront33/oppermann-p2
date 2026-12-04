import TerminalSpatialReplay.D9TerminalSpatialInput2064

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2064

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 720 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 720 784, anchorWord i = 2778653165 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 784 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 784 848, anchorWord i = 2984055228 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 848 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 848 912, anchorWord i = 5384482382 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 912 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 912 976, anchorWord i = 9939887313 := by decide +kernel

end OppermannP2.D9Terminal.H2064
