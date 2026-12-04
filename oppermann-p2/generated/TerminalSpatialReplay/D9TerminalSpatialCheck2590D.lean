import TerminalSpatialReplay.D9TerminalSpatialInput2590

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2590

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1029 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1029 1093, anchorWord i = 2250426730 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1093 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1093 1157, anchorWord i = 3715131998 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1157 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1157 1221, anchorWord i = 6233220196 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1221 41 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1221 1262, anchorWord i = 9331790590 := by decide +kernel

end OppermannP2.D9Terminal.H2590
