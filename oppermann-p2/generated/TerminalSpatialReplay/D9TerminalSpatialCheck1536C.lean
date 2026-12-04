import TerminalSpatialReplay.D9TerminalSpatialInput1536

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1536

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 667 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 667 731, anchorWord i = 28038858064 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 731 8 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 731 739, anchorWord i = 8065594793 := by decide +kernel

end OppermannP2.D9Terminal.H1536
