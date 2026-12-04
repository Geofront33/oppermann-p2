import TerminalSpatialReplay.D9TerminalSpatialInput2249

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2249

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 483 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 483 547, anchorWord i = 3166806647 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 547 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 547 611, anchorWord i = 4176970159 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 611 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 611 675, anchorWord i = 3375809288 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 675 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 675 739, anchorWord i = 3116073213 := by decide +kernel

end OppermannP2.D9Terminal.H2249
