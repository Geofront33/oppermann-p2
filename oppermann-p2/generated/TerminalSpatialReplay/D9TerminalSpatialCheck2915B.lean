import TerminalSpatialReplay.D9TerminalSpatialInput2915

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2915

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 550 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 550 614, anchorWord i = 1096575139 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 614 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 614 678, anchorWord i = 1548785191 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 678 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 678 742, anchorWord i = 2257556916 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 742 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 742 806, anchorWord i = 2394048689 := by decide +kernel

end OppermannP2.D9Terminal.H2915
