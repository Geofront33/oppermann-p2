import TerminalSpatialReplay.D9TerminalSpatialInput3128

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3128

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1340 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1340 1404, anchorWord i = 2625678699 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1404 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1404 1468, anchorWord i = 4096248570 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1468 63 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1468 1531, anchorWord i = 9756374006 := by decide +kernel

end OppermannP2.D9Terminal.H3128
