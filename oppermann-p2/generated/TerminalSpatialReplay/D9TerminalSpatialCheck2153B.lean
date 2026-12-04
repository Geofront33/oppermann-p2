import TerminalSpatialReplay.D9TerminalSpatialInput2153

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2153

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 473 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 473 537, anchorWord i = 3775219959 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 537 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 537 601, anchorWord i = 4543807371 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 601 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 601 665, anchorWord i = 3577067475 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 665 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 665 729, anchorWord i = 3343351277 := by decide +kernel

end OppermannP2.D9Terminal.H2153
