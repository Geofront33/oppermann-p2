import TerminalSpatialReplay.D9TerminalSpatialInput1716

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1716

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 171 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 171 235, anchorWord i = 634446896 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 235 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 235 299, anchorWord i = 715184660 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 299 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 299 363, anchorWord i = 1518243251 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 363 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 363 427, anchorWord i = 3139830720 := by decide +kernel

end OppermannP2.D9Terminal.H1716
