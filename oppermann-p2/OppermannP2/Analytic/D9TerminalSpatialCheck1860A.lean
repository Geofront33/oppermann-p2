import OppermannP2.Analytic.D9TerminalSpatialInput1860

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1860

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 187 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 187 251, anchorWord i = 858541216 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 251 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 251 315, anchorWord i = 1176613523 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 315 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 315 379, anchorWord i = 2394552468 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 379 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 379 443, anchorWord i = 4232511870 := by decide +kernel

end OppermannP2.D9Terminal.H1860
