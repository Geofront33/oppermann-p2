import TerminalSpatialReplay.D9TerminalSpatialInput2093

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2093

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 211 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 211 275, anchorWord i = 650469799 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 275 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 275 339, anchorWord i = 809032592 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 339 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 339 403, anchorWord i = 1582528148 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 403 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 403 467, anchorWord i = 2579276793 := by decide +kernel

end OppermannP2.D9Terminal.H2093
