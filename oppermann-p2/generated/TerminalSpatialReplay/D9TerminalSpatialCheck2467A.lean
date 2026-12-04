import TerminalSpatialReplay.D9TerminalSpatialInput2467

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2467

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 249 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 249 313, anchorWord i = 518398303 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 313 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 313 377, anchorWord i = 491344957 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 377 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 377 441, anchorWord i = 823698562 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 441 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 441 505, anchorWord i = 1379779751 := by decide +kernel

end OppermannP2.D9Terminal.H2467
