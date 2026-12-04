import TerminalSpatialReplay.D9TerminalSpatialInput2123

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2123

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 214 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 214 278, anchorWord i = 654909386 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 278 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 278 342, anchorWord i = 740629952 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 342 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 342 406, anchorWord i = 1479991765 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 406 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 406 470, anchorWord i = 2443042102 := by decide +kernel

end OppermannP2.D9Terminal.H2123
