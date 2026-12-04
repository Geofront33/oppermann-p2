import TerminalSpatialReplay.D9TerminalSpatialInput3491

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3491

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 864 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 864 928, anchorWord i = 1744072614 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 928 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 928 992, anchorWord i = 1554123439 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 992 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 992 1056, anchorWord i = 1351689993 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 1056 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 1056 1120, anchorWord i = 1278763597 := by decide +kernel

end OppermannP2.D9Terminal.H3491
