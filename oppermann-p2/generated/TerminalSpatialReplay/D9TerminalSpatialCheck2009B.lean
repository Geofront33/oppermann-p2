import TerminalSpatialReplay.D9TerminalSpatialInput2009

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2009

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 459 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 459 523, anchorWord i = 5018054571 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 523 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 523 587, anchorWord i = 4662174904 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 587 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 587 651, anchorWord i = 3966676834 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 651 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 651 715, anchorWord i = 3718907719 := by decide +kernel

end OppermannP2.D9Terminal.H2009
