import TerminalSpatialReplay.D9TerminalSpatialInput2768

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2768

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 279 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 279 343, anchorWord i = 443062345 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 343 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 343 407, anchorWord i = 423352881 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 407 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 407 471, anchorWord i = 576214462 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 471 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 471 535, anchorWord i = 922564245 := by decide +kernel

end OppermannP2.D9Terminal.H2768
