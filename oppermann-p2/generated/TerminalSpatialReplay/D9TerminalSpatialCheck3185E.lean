import TerminalSpatialReplay.D9TerminalSpatialInput3185

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3185

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1345 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1345 1409, anchorWord i = 2279027985 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1409 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1409 1473, anchorWord i = 3289851097 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1473 64 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1473 1537, anchorWord i = 6308510696 := by decide +kernel

theorem span_checked_19 : checkSpan anchor level choice 1537 23 = true := by decide +kernel
theorem span_cost_19 : ∑ i∈Ico 1537 1560, anchorWord i = 5224808343 := by decide +kernel

end OppermannP2.D9Terminal.H3185
