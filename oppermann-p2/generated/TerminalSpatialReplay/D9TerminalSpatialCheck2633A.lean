import TerminalSpatialReplay.D9TerminalSpatialInput2633

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2633

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 266 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 266 330, anchorWord i = 426586299 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 330 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 330 394, anchorWord i = 464542687 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 394 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 394 458, anchorWord i = 628358437 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 458 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 458 522, anchorWord i = 1082863993 := by decide +kernel

end OppermannP2.D9Terminal.H2633
