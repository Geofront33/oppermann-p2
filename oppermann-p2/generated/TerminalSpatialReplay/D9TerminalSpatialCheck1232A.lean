import TerminalSpatialReplay.D9TerminalSpatialInput1232

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1232

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 135 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 135 199, anchorWord i = 2944190024 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 199 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 199 263, anchorWord i = 3640304125 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 263 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 263 327, anchorWord i = 7025593520 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 327 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 327 391, anchorWord i = 4347143589 := by decide +kernel

end OppermannP2.D9Terminal.H1232
