import TerminalSpatialReplay.D9TerminalSpatialInput2548

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2548

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1025 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1025 1089, anchorWord i = 2738561265 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1089 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1089 1153, anchorWord i = 4126738049 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1153 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1153 1217, anchorWord i = 7882278997 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1217 24 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1217 1241, anchorWord i = 6617102256 := by decide +kernel

end OppermannP2.D9Terminal.H2548
