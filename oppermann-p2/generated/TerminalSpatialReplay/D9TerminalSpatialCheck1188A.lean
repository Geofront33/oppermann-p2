import TerminalSpatialReplay.D9TerminalSpatialInput1188

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1188

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 130 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 130 194, anchorWord i = 2540634439 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 194 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 194 258, anchorWord i = 6568650483 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 258 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 258 322, anchorWord i = 8668766066 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 322 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 322 386, anchorWord i = 4901304624 := by decide +kernel

end OppermannP2.D9Terminal.H1188
