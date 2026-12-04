import TerminalSpatialReplay.D9TerminalSpatialInput1625

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1625

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 420 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 420 484, anchorWord i = 11891863841 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 484 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 484 548, anchorWord i = 9125312365 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 548 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 548 612, anchorWord i = 7357833220 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 612 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 612 676, anchorWord i = 10295767480 := by decide +kernel

end OppermannP2.D9Terminal.H1625
