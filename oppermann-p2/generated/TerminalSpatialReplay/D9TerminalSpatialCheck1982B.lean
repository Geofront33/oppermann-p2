import TerminalSpatialReplay.D9TerminalSpatialInput1982

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1982

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 456 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 456 520, anchorWord i = 5148951516 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 520 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 520 584, anchorWord i = 4822920692 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 584 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 584 648, anchorWord i = 4061925805 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 648 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 648 712, anchorWord i = 3639353694 := by decide +kernel

end OppermannP2.D9Terminal.H1982
