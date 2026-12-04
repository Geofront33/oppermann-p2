import TerminalSpatialReplay.D9TerminalSpatialInput1648

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1648

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 422 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 422 486, anchorWord i = 22179982245 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 486 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 486 550, anchorWord i = 21353012465 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 550 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 550 614, anchorWord i = 17457388419 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 614 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 614 678, anchorWord i = 11292287973 := by decide +kernel

end OppermannP2.D9Terminal.H1648
