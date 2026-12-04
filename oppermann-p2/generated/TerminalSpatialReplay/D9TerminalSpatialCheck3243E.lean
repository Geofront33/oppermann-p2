import TerminalSpatialReplay.D9TerminalSpatialInput3243

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3243

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1351 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1351 1415, anchorWord i = 2052412343 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1415 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1415 1479, anchorWord i = 2783646829 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1479 64 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1479 1543, anchorWord i = 4646833500 := by decide +kernel

theorem span_checked_19 : checkSpan anchor level choice 1543 46 = true := by decide +kernel
theorem span_cost_19 : ∑ i∈Ico 1543 1589, anchorWord i = 8067932357 := by decide +kernel

end OppermannP2.D9Terminal.H3243
