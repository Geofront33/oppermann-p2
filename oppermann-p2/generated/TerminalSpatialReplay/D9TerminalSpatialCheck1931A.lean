import TerminalSpatialReplay.D9TerminalSpatialInput1931

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1931

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 195 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 195 259, anchorWord i = 870892273 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 259 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 259 323, anchorWord i = 997540315 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 323 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 323 387, anchorWord i = 2080756383 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 387 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 387 451, anchorWord i = 3554467704 := by decide +kernel

end OppermannP2.D9Terminal.H1931
