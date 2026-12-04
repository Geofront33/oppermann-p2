import TerminalSpatialReplay.D9TerminalSpatialInput1205

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1205

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 387 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 387 451, anchorWord i = 4563588481 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 451 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 451 515, anchorWord i = 6183136735 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 515 50 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 515 565, anchorWord i = 10858049215 := by decide +kernel

end OppermannP2.D9Terminal.H1205
