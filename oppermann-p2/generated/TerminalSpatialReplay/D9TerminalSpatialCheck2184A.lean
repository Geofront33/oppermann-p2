import TerminalSpatialReplay.D9TerminalSpatialInput2184

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2184

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 220 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 220 284, anchorWord i = 690503772 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 284 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 284 348, anchorWord i = 653069242 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 348 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 348 412, anchorWord i = 1367407340 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 412 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 412 476, anchorWord i = 2178845610 := by decide +kernel

end OppermannP2.D9Terminal.H2184
