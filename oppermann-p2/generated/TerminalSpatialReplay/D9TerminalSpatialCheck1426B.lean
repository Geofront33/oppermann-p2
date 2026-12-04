import TerminalSpatialReplay.D9TerminalSpatialInput1426

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1426

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 399 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 399 463, anchorWord i = 13392137194 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 463 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 463 527, anchorWord i = 10505192197 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 527 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 527 591, anchorWord i = 4754817282 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 591 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 591 655, anchorWord i = 16819951091 := by decide +kernel

end OppermannP2.D9Terminal.H1426
