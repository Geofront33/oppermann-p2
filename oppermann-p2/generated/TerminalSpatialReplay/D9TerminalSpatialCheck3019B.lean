import TerminalSpatialReplay.D9TerminalSpatialInput3019

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3019

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 561 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 561 625, anchorWord i = 970244601 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 625 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 625 689, anchorWord i = 1332541602 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 689 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 689 753, anchorWord i = 1956262776 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 753 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 753 817, anchorWord i = 2304318805 := by decide +kernel

end OppermannP2.D9Terminal.H3019
