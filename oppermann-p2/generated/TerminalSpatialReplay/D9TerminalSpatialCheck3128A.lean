import TerminalSpatialReplay.D9TerminalSpatialInput3128

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3128

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 316 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 316 380, anchorWord i = 376924347 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 380 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 380 444, anchorWord i = 357660105 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 444 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 444 508, anchorWord i = 391228711 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 508 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 508 572, anchorWord i = 651914273 := by decide +kernel

end OppermannP2.D9Terminal.H3128
