import TerminalSpatialReplay.D9TerminalSpatialInput1227

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1227

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 390 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 390 454, anchorWord i = 4955341074 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 454 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 454 518, anchorWord i = 5143314218 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 518 58 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 518 576, anchorWord i = 12045053489 := by decide +kernel

end OppermannP2.D9Terminal.H1227
