import TerminalSpatialReplay.D9TerminalSpatialInput2036

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2036

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 717 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 717 781, anchorWord i = 2823750463 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 781 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 781 845, anchorWord i = 3197226894 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 845 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 845 909, anchorWord i = 5862702802 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 909 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 909 973, anchorWord i = 11973993471 := by decide +kernel

end OppermannP2.D9Terminal.H2036
