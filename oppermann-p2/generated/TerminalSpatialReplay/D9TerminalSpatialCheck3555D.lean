import TerminalSpatialReplay.D9TerminalSpatialInput3555

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3555

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1127 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1127 1191, anchorWord i = 1188141909 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1191 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1191 1255, anchorWord i = 1178301295 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1255 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1255 1319, anchorWord i = 739895732 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1319 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1319 1383, anchorWord i = 1015019001 := by decide +kernel

end OppermannP2.D9Terminal.H3555
