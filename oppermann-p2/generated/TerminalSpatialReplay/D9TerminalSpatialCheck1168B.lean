import TerminalSpatialReplay.D9TerminalSpatialInput1168

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1168

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 383 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 383 447, anchorWord i = 5161270676 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 447 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 447 511, anchorWord i = 7640326648 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 511 36 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 511 547, anchorWord i = 8754393888 := by decide +kernel

end OppermannP2.D9Terminal.H1168
