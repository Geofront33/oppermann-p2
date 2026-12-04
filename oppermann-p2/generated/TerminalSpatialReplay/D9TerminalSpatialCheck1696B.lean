import TerminalSpatialReplay.D9TerminalSpatialInput1696

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1696

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 427 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 427 491, anchorWord i = 16354274919 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 491 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 491 555, anchorWord i = 15116092224 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 555 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 555 619, anchorWord i = 14893784455 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 619 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 619 683, anchorWord i = 8178946797 := by decide +kernel

end OppermannP2.D9Terminal.H1696
