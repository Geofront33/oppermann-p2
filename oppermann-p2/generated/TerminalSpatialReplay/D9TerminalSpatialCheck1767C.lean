import TerminalSpatialReplay.D9TerminalSpatialInput1767

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1767

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 688 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 688 752, anchorWord i = 3867065141 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 752 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 752 816, anchorWord i = 8257789757 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 816 28 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 816 844, anchorWord i = 7210179227 := by decide +kernel

end OppermannP2.D9Terminal.H1767
