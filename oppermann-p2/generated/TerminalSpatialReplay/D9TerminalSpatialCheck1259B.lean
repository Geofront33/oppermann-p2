import TerminalSpatialReplay.D9TerminalSpatialInput1259

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1259

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 394 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 394 458, anchorWord i = 5592558578 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 458 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 458 522, anchorWord i = 3897388971 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 522 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 522 586, anchorWord i = 10322153071 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 586 5 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 586 591, anchorWord i = 1516736979 := by decide +kernel

end OppermannP2.D9Terminal.H1259
