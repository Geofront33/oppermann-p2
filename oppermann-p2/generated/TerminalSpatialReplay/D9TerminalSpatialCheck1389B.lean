import TerminalSpatialReplay.D9TerminalSpatialInput1389

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1389

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 395 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 395 459, anchorWord i = 13893626021 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 459 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 459 523, anchorWord i = 8194725790 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 523 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 523 587, anchorWord i = 6622168227 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 587 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 587 651, anchorWord i = 19032635203 := by decide +kernel

end OppermannP2.D9Terminal.H1389
