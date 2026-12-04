import TerminalSpatialReplay.D9TerminalSpatialInput3303

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3303

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1101 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1101 1165, anchorWord i = 1330011168 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1165 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1165 1229, anchorWord i = 834849532 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1229 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1229 1293, anchorWord i = 1392428837 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1293 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1293 1357, anchorWord i = 1143213895 := by decide +kernel

end OppermannP2.D9Terminal.H3303
