import TerminalSpatialReplay.D9TerminalSpatialInput2318

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2318

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 234 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 234 298, anchorWord i = 572192815 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 298 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 298 362, anchorWord i = 603273841 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 362 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 362 426, anchorWord i = 1059881060 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 426 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 426 490, anchorWord i = 1787368620 := by decide +kernel

end OppermannP2.D9Terminal.H2318
