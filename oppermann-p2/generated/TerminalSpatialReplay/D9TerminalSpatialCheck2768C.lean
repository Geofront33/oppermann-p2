import TerminalSpatialReplay.D9TerminalSpatialInput2768

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2768

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 791 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 791 855, anchorWord i = 2166852923 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 855 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 855 919, anchorWord i = 2015972993 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 919 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 919 983, anchorWord i = 1914034682 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 983 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 983 1047, anchorWord i = 1419414871 := by decide +kernel

end OppermannP2.D9Terminal.H2768
