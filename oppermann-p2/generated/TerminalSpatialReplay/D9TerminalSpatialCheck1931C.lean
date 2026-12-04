import TerminalSpatialReplay.D9TerminalSpatialInput1931

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1931

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 707 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 707 771, anchorWord i = 3677179612 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 771 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 771 835, anchorWord i = 4875375647 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 835 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 835 899, anchorWord i = 9394061642 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 899 34 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 899 933, anchorWord i = 11317717551 := by decide +kernel

end OppermannP2.D9Terminal.H1931
