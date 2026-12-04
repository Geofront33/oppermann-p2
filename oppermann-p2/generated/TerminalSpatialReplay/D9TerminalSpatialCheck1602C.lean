import TerminalSpatialReplay.D9TerminalSpatialInput1602

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1602

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 673 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 673 737, anchorWord i = 19393308005 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 737 35 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 737 772, anchorWord i = 38290168329 := by decide +kernel

end OppermannP2.D9Terminal.H1602
