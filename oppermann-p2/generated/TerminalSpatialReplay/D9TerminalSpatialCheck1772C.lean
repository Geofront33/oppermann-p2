import TerminalSpatialReplay.D9TerminalSpatialInput1772

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1772

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 691 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 691 755, anchorWord i = 9254167124 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 755 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 755 819, anchorWord i = 22457426154 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 819 38 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 819 857, anchorWord i = 39409499798 := by decide +kernel

end OppermannP2.D9Terminal.H1772
