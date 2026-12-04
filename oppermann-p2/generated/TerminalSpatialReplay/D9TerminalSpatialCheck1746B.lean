import TerminalSpatialReplay.D9TerminalSpatialInput1746

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1746

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 432 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 432 496, anchorWord i = 11191423696 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 496 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 496 560, anchorWord i = 10522056132 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 560 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 560 624, anchorWord i = 9637968465 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 624 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 624 688, anchorWord i = 7178073393 := by decide +kernel

end OppermannP2.D9Terminal.H1746
