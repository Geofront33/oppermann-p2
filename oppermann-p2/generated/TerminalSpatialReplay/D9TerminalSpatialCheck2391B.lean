import TerminalSpatialReplay.D9TerminalSpatialInput2391

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2391

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 497 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 497 561, anchorWord i = 2341617872 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 561 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 561 625, anchorWord i = 3579049518 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 625 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 625 689, anchorWord i = 3351294669 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 689 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 689 753, anchorWord i = 2852746493 := by decide +kernel

end OppermannP2.D9Terminal.H2391
