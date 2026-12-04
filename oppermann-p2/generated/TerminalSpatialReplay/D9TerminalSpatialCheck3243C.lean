import TerminalSpatialReplay.D9TerminalSpatialInput3243

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3243

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 839 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 839 903, anchorWord i = 1993679183 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 903 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 903 967, anchorWord i = 1595801074 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 967 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 967 1031, anchorWord i = 1497884242 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 1031 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 1031 1095, anchorWord i = 1443629957 := by decide +kernel

end OppermannP2.D9Terminal.H3243
