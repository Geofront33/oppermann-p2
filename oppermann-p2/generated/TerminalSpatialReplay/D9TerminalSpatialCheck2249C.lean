import TerminalSpatialReplay.D9TerminalSpatialInput2249

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2249

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 739 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 739 803, anchorWord i = 2841779857 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 803 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 803 867, anchorWord i = 2252917966 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 867 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 867 931, anchorWord i = 2537710849 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 931 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 931 995, anchorWord i = 4524605920 := by decide +kernel

end OppermannP2.D9Terminal.H2249
