import TerminalSpatialReplay.D9TerminalSpatialInput2153

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2153

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 729 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 729 793, anchorWord i = 2485367857 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 793 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 793 857, anchorWord i = 2569889750 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 857 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 857 921, anchorWord i = 3755718414 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 921 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 921 985, anchorWord i = 6369903812 := by decide +kernel

end OppermannP2.D9Terminal.H2153
