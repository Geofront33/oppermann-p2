import TerminalSpatialReplay.D9TerminalSpatialInput1821

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1821

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 181 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 181 245, anchorWord i = 1473008346 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 245 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 245 309, anchorWord i = 1387367563 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 309 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 309 373, anchorWord i = 2106330466 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 373 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 373 437, anchorWord i = 3770861001 := by decide +kernel

end OppermannP2.D9Terminal.H1821
