import TerminalSpatialReplay.D9TerminalSpatialInput1407

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1407

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 653 17 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 653 670, anchorWord i = 11453898913 := by decide +kernel

end OppermannP2.D9Terminal.H1407
