import TerminalSpatialReplay.D9TerminalSpatialInput2865

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2865

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1057 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1057 1121, anchorWord i = 1510818295 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1121 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1121 1185, anchorWord i = 1381384153 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1185 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1185 1249, anchorWord i = 2607876606 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1249 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1249 1313, anchorWord i = 3663978687 := by decide +kernel

end OppermannP2.D9Terminal.H2865
