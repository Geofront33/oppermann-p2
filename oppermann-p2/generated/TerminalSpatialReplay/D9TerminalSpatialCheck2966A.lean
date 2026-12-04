import TerminalSpatialReplay.D9TerminalSpatialInput2966

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2966

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 299 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 299 363, anchorWord i = 387383545 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 363 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 363 427, anchorWord i = 410820101 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 427 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 427 491, anchorWord i = 413979813 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 491 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 491 555, anchorWord i = 749867236 := by decide +kernel

end OppermannP2.D9Terminal.H2966
