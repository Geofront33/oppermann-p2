import TerminalSpatialReplay.D9TerminalSpatialInput2354

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2354

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 749 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 749 813, anchorWord i = 2728844971 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 813 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 813 877, anchorWord i = 2020753209 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 877 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 877 941, anchorWord i = 2301827581 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 941 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 941 1005, anchorWord i = 3115434506 := by decide +kernel

end OppermannP2.D9Terminal.H2354
