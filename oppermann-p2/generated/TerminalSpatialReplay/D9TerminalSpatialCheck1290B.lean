import TerminalSpatialReplay.D9TerminalSpatialInput1290

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1290

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 385 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 385 449, anchorWord i = 6295926815 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 449 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 449 513, anchorWord i = 9562482162 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 513 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 513 577, anchorWord i = 16273376352 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 577 35 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 577 612, anchorWord i = 16562436142 := by decide +kernel

end OppermannP2.D9Terminal.H1290
