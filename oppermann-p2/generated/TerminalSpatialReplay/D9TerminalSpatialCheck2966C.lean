import TerminalSpatialReplay.D9TerminalSpatialInput2966

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2966

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 811 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 811 875, anchorWord i = 1927454118 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 875 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 875 939, anchorWord i = 1820354249 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 939 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 939 1003, anchorWord i = 1760831791 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 1003 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 1003 1067, anchorWord i = 1509196889 := by decide +kernel

end OppermannP2.D9Terminal.H2966
