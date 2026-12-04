import TerminalSpatialReplay.D9TerminalSpatialInput3128

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3128

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 572 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 572 636, anchorWord i = 881933125 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 636 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 636 700, anchorWord i = 1195867913 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 700 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 700 764, anchorWord i = 1673882755 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 764 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 764 828, anchorWord i = 2188890801 := by decide +kernel

end OppermannP2.D9Terminal.H3128
