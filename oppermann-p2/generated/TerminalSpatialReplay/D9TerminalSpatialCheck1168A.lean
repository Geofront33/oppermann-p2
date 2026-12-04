import TerminalSpatialReplay.D9TerminalSpatialInput1168

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1168

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 127 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 127 191, anchorWord i = 3011899831 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 191 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 191 255, anchorWord i = 6488928948 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 255 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 255 319, anchorWord i = 9489249280 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 319 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 319 383, anchorWord i = 4358104114 := by decide +kernel

end OppermannP2.D9Terminal.H1168
