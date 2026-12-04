import TerminalSpatialReplay.D9TerminalSpatialInput2318

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2318

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1002 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1002 1066, anchorWord i = 5737546237 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1066 60 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1066 1126, anchorWord i = 12895671960 := by decide +kernel

end OppermannP2.D9Terminal.H2318
