import TerminalSpatialReplay.D9TerminalSpatialInput2507

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2507

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1021 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1021 1085, anchorWord i = 3061412078 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1085 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1085 1149, anchorWord i = 4825182233 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1149 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1149 1213, anchorWord i = 10595505056 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1213 8 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1213 1221, anchorWord i = 2798608459 := by decide +kernel

end OppermannP2.D9Terminal.H2507
