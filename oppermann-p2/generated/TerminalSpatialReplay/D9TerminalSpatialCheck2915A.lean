import TerminalSpatialReplay.D9TerminalSpatialInput2915

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2915

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 294 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 294 358, anchorWord i = 383337635 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 358 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 358 422, anchorWord i = 368220514 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 422 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 422 486, anchorWord i = 405906093 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 486 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 486 550, anchorWord i = 765162955 := by decide +kernel

end OppermannP2.D9Terminal.H2915
