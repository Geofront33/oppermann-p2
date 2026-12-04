import TerminalSpatialReplay.D9TerminalSpatialInput1217

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1217

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 389 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 389 453, anchorWord i = 5809817193 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 453 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 453 517, anchorWord i = 6163464921 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 517 54 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 517 571, anchorWord i = 10641674042 := by decide +kernel

end OppermannP2.D9Terminal.H1217
