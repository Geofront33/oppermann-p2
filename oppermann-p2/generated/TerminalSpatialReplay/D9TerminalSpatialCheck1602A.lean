import TerminalSpatialReplay.D9TerminalSpatialInput1602

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1602

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 161 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 161 225, anchorWord i = 1489012626 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 225 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 225 289, anchorWord i = 2196310976 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 289 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 289 353, anchorWord i = 4507639936 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 353 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 353 417, anchorWord i = 9836747543 := by decide +kernel

end OppermannP2.D9Terminal.H1602
