import TerminalSpatialReplay.D9TerminalSpatialInput2391

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2391

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 241 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 241 305, anchorWord i = 507927880 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 305 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 305 369, anchorWord i = 558290030 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 369 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 369 433, anchorWord i = 952599137 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 433 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 433 497, anchorWord i = 1517128700 := by decide +kernel

end OppermannP2.D9Terminal.H2391
