import TerminalSpatialReplay.D9TerminalSpatialInput1772

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1772

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 435 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 435 499, anchorWord i = 10110561849 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 499 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 499 563, anchorWord i = 9851896998 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 563 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 563 627, anchorWord i = 7583899726 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 627 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 627 691, anchorWord i = 5910673065 := by decide +kernel

end OppermannP2.D9Terminal.H1772
