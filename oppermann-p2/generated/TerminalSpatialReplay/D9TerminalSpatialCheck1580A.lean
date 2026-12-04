import TerminalSpatialReplay.D9TerminalSpatialInput1580

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1580

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 159 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 159 223, anchorWord i = 811432295 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 223 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 223 287, anchorWord i = 1753320001 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 287 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 287 351, anchorWord i = 3923551106 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 351 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 351 415, anchorWord i = 9647195826 := by decide +kernel

end OppermannP2.D9Terminal.H1580
