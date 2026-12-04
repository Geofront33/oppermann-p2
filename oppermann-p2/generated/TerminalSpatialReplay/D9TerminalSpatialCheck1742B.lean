import TerminalSpatialReplay.D9TerminalSpatialInput1742

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1742

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 429 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 429 493, anchorWord i = 5504062741 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 493 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 493 557, anchorWord i = 3570711457 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 557 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 557 621, anchorWord i = 3653677605 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 621 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 621 685, anchorWord i = 3790389424 := by decide +kernel

end OppermannP2.D9Terminal.H1742
