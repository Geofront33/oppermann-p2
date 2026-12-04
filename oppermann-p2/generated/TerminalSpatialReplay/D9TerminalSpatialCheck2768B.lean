import TerminalSpatialReplay.D9TerminalSpatialInput2768

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2768

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 535 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 535 599, anchorWord i = 1337026386 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 599 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 599 663, anchorWord i = 1939993547 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 663 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 663 727, anchorWord i = 2737562453 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 727 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 727 791, anchorWord i = 2523901600 := by decide +kernel

end OppermannP2.D9Terminal.H2768
