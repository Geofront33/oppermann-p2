import TerminalSpatialReplay.D9TerminalSpatialInput1346

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1346

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 136 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 136 200, anchorWord i = 3822230037 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 200 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 200 264, anchorWord i = 3131335787 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 264 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 264 328, anchorWord i = 5746648533 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 328 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 328 392, anchorWord i = 7104612312 := by decide +kernel

end OppermannP2.D9Terminal.H1346
