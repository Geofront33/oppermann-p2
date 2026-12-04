import TerminalSpatialReplay.D9TerminalSpatialInput1772

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1772

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 179 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 179 243, anchorWord i = 1833040432 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 243 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 243 307, anchorWord i = 2335493918 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 307 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 307 371, anchorWord i = 4244194600 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 371 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 371 435, anchorWord i = 7016262182 := by decide +kernel

end OppermannP2.D9Terminal.H1772
