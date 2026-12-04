import TerminalSpatialReplay.D9TerminalSpatialInput2865

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2865

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 801 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 801 865, anchorWord i = 1990297479 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 865 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 865 929, anchorWord i = 1916005062 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 929 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 929 993, anchorWord i = 1821240971 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 993 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 993 1057, anchorWord i = 1264640287 := by decide +kernel

end OppermannP2.D9Terminal.H2865
