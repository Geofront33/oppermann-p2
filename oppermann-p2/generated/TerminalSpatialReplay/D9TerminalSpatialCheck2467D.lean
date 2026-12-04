import TerminalSpatialReplay.D9TerminalSpatialInput2467

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2467

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1017 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1017 1081, anchorWord i = 3598322511 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1081 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1081 1145, anchorWord i = 5613146979 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1145 56 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1145 1201, anchorWord i = 11819845366 := by decide +kernel

end OppermannP2.D9Terminal.H2467
