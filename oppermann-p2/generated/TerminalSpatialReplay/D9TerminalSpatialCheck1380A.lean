import TerminalSpatialReplay.D9TerminalSpatialInput1380

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1380

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 139 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 139 203, anchorWord i = 3572205974 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 203 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 203 267, anchorWord i = 2793571578 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 267 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 267 331, anchorWord i = 6135624335 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 331 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 331 395, anchorWord i = 11404921128 := by decide +kernel

end OppermannP2.D9Terminal.H1380
