import TerminalSpatialReplay.D9TerminalSpatialInput1185

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1185

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 385 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 385 449, anchorWord i = 5347526504 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 449 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 449 513, anchorWord i = 6514963994 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 513 42 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 513 555, anchorWord i = 10271436759 := by decide +kernel

end OppermannP2.D9Terminal.H1185
