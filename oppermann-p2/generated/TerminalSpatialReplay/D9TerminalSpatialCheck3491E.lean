import TerminalSpatialReplay.D9TerminalSpatialInput3491

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3491

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1376 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1376 1440, anchorWord i = 941162456 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1440 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1440 1504, anchorWord i = 1670461811 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1504 64 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1504 1568, anchorWord i = 2128219882 := by decide +kernel

theorem span_checked_19 : checkSpan anchor level choice 1568 64 = true := by decide +kernel
theorem span_cost_19 : ∑ i∈Ico 1568 1632, anchorWord i = 3086396635 := by decide +kernel

end OppermannP2.D9Terminal.H3491
