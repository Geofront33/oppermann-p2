import TerminalSpatialReplay.D9TerminalSpatialInput3243

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3243

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 583 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 583 647, anchorWord i = 749942941 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 647 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 647 711, anchorWord i = 1018692503 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 711 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 711 775, anchorWord i = 1425105382 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 775 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 775 839, anchorWord i = 1883849007 := by decide +kernel

end OppermannP2.D9Terminal.H3243
