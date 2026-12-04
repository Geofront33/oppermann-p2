import TerminalSpatialReplay.D9TerminalSpatialInput2354

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2354

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 237 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 237 301, anchorWord i = 528305001 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 301 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 301 365, anchorWord i = 612955167 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 365 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 365 429, anchorWord i = 994271111 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 429 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 429 493, anchorWord i = 1634373681 := by decide +kernel

end OppermannP2.D9Terminal.H2354
