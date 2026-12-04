import TerminalSpatialReplay.D9TerminalSpatialInput1447

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1447

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 145 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 145 209, anchorWord i = 1996182856 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 209 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 209 273, anchorWord i = 3363622217 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 273 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 273 337, anchorWord i = 8783169755 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 337 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 337 401, anchorWord i = 14641378878 := by decide +kernel

end OppermannP2.D9Terminal.H1447
