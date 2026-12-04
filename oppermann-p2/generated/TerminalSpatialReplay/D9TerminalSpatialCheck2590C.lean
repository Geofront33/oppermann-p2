import TerminalSpatialReplay.D9TerminalSpatialInput2590

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2590

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 773 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 773 837, anchorWord i = 2353022525 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 837 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 837 901, anchorWord i = 2276555908 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 901 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 901 965, anchorWord i = 1539935420 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 965 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 965 1029, anchorWord i = 2194785632 := by decide +kernel

end OppermannP2.D9Terminal.H2590
