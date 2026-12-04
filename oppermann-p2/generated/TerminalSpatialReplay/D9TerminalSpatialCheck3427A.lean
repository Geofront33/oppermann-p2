import TerminalSpatialReplay.D9TerminalSpatialInput3427

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3427

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 346 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 346 410, anchorWord i = 265693620 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 410 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 410 474, anchorWord i = 308845961 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 474 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 474 538, anchorWord i = 279144007 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 538 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 538 602, anchorWord i = 430973239 := by decide +kernel

end OppermannP2.D9Terminal.H3427
