import TerminalSpatialReplay.D9TerminalSpatialInput2865

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2865

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 289 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 289 353, anchorWord i = 416614578 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 353 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 353 417, anchorWord i = 362380915 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 417 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 417 481, anchorWord i = 462093276 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 481 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 481 545, anchorWord i = 812168801 := by decide +kernel

end OppermannP2.D9Terminal.H2865
