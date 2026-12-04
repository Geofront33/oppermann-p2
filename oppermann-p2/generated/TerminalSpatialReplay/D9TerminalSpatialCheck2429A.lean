import TerminalSpatialReplay.D9TerminalSpatialInput2429

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2429

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 245 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 245 309, anchorWord i = 512929348 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 309 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 309 373, anchorWord i = 521572432 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 373 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 373 437, anchorWord i = 886701992 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 437 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 437 501, anchorWord i = 1460341921 := by decide +kernel

end OppermannP2.D9Terminal.H2429
