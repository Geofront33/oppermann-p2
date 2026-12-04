import TerminalSpatialReplay.D9TerminalSpatialInput1931

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1931

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 451 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 451 515, anchorWord i = 5554464599 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 515 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 515 579, anchorWord i = 4916375208 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 579 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 579 643, anchorWord i = 4280433471 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 643 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 643 707, anchorWord i = 3356139095 := by decide +kernel

end OppermannP2.D9Terminal.H1931
