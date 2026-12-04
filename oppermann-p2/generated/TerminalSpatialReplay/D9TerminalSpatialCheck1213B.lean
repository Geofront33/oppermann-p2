import TerminalSpatialReplay.D9TerminalSpatialInput1213

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1213

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 389 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 389 453, anchorWord i = 4901555792 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 453 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 453 517, anchorWord i = 5666130546 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 517 52 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 517 569, anchorWord i = 10909943539 := by decide +kernel

end OppermannP2.D9Terminal.H1213
