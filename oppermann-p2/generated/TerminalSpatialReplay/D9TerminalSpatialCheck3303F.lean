import TerminalSpatialReplay.D9TerminalSpatialInput3303

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3303

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_20 : checkSpan anchor level choice 1613 6 = true := by decide +kernel
theorem span_cost_20 : ∑ i∈Ico 1613 1619, anchorWord i = 1594675849 := by decide +kernel

end OppermannP2.D9Terminal.H3303
