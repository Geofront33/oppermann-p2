import TerminalSpatialReplay.D9TerminalSpatialInput1342

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1342

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 390 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 390 454, anchorWord i = 9672256905 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 454 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 454 518, anchorWord i = 6955907512 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 518 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 518 582, anchorWord i = 9104246214 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 582 54 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 582 636, anchorWord i = 20488937206 := by decide +kernel

end OppermannP2.D9Terminal.H1342
