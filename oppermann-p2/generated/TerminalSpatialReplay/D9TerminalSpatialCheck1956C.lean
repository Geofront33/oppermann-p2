import TerminalSpatialReplay.D9TerminalSpatialInput1956

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1956

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 709 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 709 773, anchorWord i = 3004643950 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 773 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 773 837, anchorWord i = 4495921334 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 837 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 837 901, anchorWord i = 8187891472 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 901 44 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 901 945, anchorWord i = 12561164378 := by decide +kernel

end OppermannP2.D9Terminal.H1956
