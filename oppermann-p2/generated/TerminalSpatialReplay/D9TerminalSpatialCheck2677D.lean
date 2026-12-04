import TerminalSpatialReplay.D9TerminalSpatialInput2677

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2677

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1038 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1038 1102, anchorWord i = 1781584883 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1102 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1102 1166, anchorWord i = 2968536982 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1166 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1166 1230, anchorWord i = 4351786973 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1230 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1230 1294, anchorWord i = 9031082429 := by decide +kernel

end OppermannP2.D9Terminal.H2677
