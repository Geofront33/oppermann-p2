import TerminalSpatialReplay.D9TerminalSpatialInput1508

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1508

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 151 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 151 215, anchorWord i = 1245987390 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 215 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 215 279, anchorWord i = 3199797785 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 279 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 279 343, anchorWord i = 6567376544 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 343 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 343 407, anchorWord i = 10559193972 := by decide +kernel

end OppermannP2.D9Terminal.H1508
