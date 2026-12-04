import TerminalSpatialReplay.D9TerminalSpatialInput3427

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3427

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1370 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1370 1434, anchorWord i = 1287092689 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1434 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1434 1498, anchorWord i = 1805526925 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1498 64 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1498 1562, anchorWord i = 2516781559 := by decide +kernel

theorem span_checked_19 : checkSpan anchor level choice 1562 64 = true := by decide +kernel
theorem span_cost_19 : ∑ i∈Ico 1562 1626, anchorWord i = 4002143203 := by decide +kernel

end OppermannP2.D9Terminal.H3427
