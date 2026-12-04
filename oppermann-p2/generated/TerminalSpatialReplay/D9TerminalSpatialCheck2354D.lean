import TerminalSpatialReplay.D9TerminalSpatialInput2354

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2354

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1005 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1005 1069, anchorWord i = 5039159388 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1069 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1069 1133, anchorWord i = 10522156701 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1133 11 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1133 1144, anchorWord i = 3913998127 := by decide +kernel

end OppermannP2.D9Terminal.H2354
