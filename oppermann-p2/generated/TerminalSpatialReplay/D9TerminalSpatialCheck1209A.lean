import TerminalSpatialReplay.D9TerminalSpatialInput1209

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1209

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 133 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 133 197, anchorWord i = 3339590176 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 197 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 197 261, anchorWord i = 5207692729 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 261 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 261 325, anchorWord i = 8504816637 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 325 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 325 389, anchorWord i = 4164747798 := by decide +kernel

end OppermannP2.D9Terminal.H1209
