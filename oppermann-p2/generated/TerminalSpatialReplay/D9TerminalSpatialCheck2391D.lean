import TerminalSpatialReplay.D9TerminalSpatialInput2391

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2391

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1009 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1009 1073, anchorWord i = 4404277831 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1073 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1073 1137, anchorWord i = 8239022421 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1137 26 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1137 1163, anchorWord i = 7395259827 := by decide +kernel

end OppermannP2.D9Terminal.H2391
