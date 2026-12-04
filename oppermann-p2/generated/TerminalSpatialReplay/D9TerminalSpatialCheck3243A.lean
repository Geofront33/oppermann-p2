import TerminalSpatialReplay.D9TerminalSpatialInput3243

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3243

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 327 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 327 391, anchorWord i = 337357671 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 391 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 391 455, anchorWord i = 298569516 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 455 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 455 519, anchorWord i = 311708992 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 519 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 519 583, anchorWord i = 542327377 := by decide +kernel

end OppermannP2.D9Terminal.H3243
