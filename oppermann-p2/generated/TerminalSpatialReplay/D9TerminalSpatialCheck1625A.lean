import TerminalSpatialReplay.D9TerminalSpatialInput1625

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1625

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 164 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 164 228, anchorWord i = 2399048867 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 228 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 228 292, anchorWord i = 2747096860 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 292 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 292 356, anchorWord i = 5435449044 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 356 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 356 420, anchorWord i = 12648361471 := by decide +kernel

end OppermannP2.D9Terminal.H1625
