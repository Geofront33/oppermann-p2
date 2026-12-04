import TerminalSpatialReplay.D9TerminalSpatialInput1435

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1435

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 401 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 401 465, anchorWord i = 12937095127 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 465 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 465 529, anchorWord i = 12183909395 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 529 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 529 593, anchorWord i = 5085151250 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 593 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 593 657, anchorWord i = 30241640703 := by decide +kernel

end OppermannP2.D9Terminal.H1435
