import TerminalSpatialReplay.D9TerminalSpatialInput1716

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1716

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 683 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 683 747, anchorWord i = 4757423894 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 747 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 747 811, anchorWord i = 9124404752 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 811 8 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 811 819, anchorWord i = 3053717181 := by decide +kernel

end OppermannP2.D9Terminal.H1716
