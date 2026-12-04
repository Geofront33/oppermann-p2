import TerminalSpatialReplay.D9TerminalSpatialInput1799

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1799

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 693 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 693 757, anchorWord i = 8387488693 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 757 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 757 821, anchorWord i = 24318116831 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 821 50 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 821 871, anchorWord i = 46141909825 := by decide +kernel

end OppermannP2.D9Terminal.H1799
