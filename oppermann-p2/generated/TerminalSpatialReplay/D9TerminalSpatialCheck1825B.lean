import TerminalSpatialReplay.D9TerminalSpatialInput1825

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1825

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 440 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 440 504, anchorWord i = 5020057048 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 504 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 504 568, anchorWord i = 4345267327 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 568 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 568 632, anchorWord i = 4043184874 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 632 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 632 696, anchorWord i = 3239283923 := by decide +kernel

end OppermannP2.D9Terminal.H1825
