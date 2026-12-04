import TerminalSpatialReplay.D9TerminalSpatialInput2429

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2429

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1013 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1013 1077, anchorWord i = 4029726694 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1077 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1077 1141, anchorWord i = 6681927341 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1141 41 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1141 1182, anchorWord i = 9829329450 := by decide +kernel

end OppermannP2.D9Terminal.H2429
