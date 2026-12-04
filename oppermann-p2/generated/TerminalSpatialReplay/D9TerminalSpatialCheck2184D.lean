import TerminalSpatialReplay.D9TerminalSpatialInput2184

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2184

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 988 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 988 1052, anchorWord i = 12382089707 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1052 7 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1052 1059, anchorWord i = 2825492267 := by decide +kernel

end OppermannP2.D9Terminal.H2184
