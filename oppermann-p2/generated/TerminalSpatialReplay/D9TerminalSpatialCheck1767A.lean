import TerminalSpatialReplay.D9TerminalSpatialInput1767

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1767

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 176 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 176 240, anchorWord i = 1216584698 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 240 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 240 304, anchorWord i = 1127392806 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 304 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 304 368, anchorWord i = 2451894109 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 368 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 368 432, anchorWord i = 4388005709 := by decide +kernel

end OppermannP2.D9Terminal.H1767
