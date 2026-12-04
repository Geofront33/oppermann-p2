import TerminalSpatialReplay.D9TerminalSpatialInput1313

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1313

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 132 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 132 196, anchorWord i = 2830978149 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 196 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 196 260, anchorWord i = 3458817920 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 260 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 260 324, anchorWord i = 6291923568 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 324 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 324 388, anchorWord i = 7824185925 := by decide +kernel

end OppermannP2.D9Terminal.H1313
