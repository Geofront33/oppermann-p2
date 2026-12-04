import TerminalSpatialReplay.D9TerminalSpatialInput1558

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1558

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 669 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 669 733, anchorWord i = 24520911874 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 733 17 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 733 750, anchorWord i = 23402469925 := by decide +kernel

end OppermannP2.D9Terminal.H1558
