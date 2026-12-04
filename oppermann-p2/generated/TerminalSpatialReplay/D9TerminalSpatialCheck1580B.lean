import TerminalSpatialReplay.D9TerminalSpatialInput1580

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1580

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 415 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 415 479, anchorWord i = 7460806757 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 479 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 479 543, anchorWord i = 6103555294 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 543 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 543 607, anchorWord i = 7020044650 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 607 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 607 671, anchorWord i = 10841348894 := by decide +kernel

end OppermannP2.D9Terminal.H1580
