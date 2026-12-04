import TerminalSpatialReplay.D9TerminalSpatialInput1487

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1487

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 148 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 148 212, anchorWord i = 1372145769 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 212 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 212 276, anchorWord i = 3507488600 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 276 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 276 340, anchorWord i = 7620042772 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 340 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 340 404, anchorWord i = 12320850035 := by decide +kernel

end OppermannP2.D9Terminal.H1487
