import TerminalSpatialReplay.D9TerminalSpatialInput3243

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3243

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1095 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1095 1159, anchorWord i = 1313872017 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1159 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1159 1223, anchorWord i = 960462072 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1223 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1223 1287, anchorWord i = 1320026636 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1287 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1287 1351, anchorWord i = 1229550897 := by decide +kernel

end OppermannP2.D9Terminal.H3243
