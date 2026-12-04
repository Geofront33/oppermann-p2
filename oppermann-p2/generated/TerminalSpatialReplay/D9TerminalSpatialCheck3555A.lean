import TerminalSpatialReplay.D9TerminalSpatialInput3555

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3555

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 359 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 359 423, anchorWord i = 276369700 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 423 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 423 487, anchorWord i = 252744309 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 487 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 487 551, anchorWord i = 289899123 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 551 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 551 615, anchorWord i = 369635889 := by decide +kernel

end OppermannP2.D9Terminal.H3555
