import TerminalSpatialReplay.D9TerminalSpatialInput3491

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3491

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_20 : checkSpan anchor level choice 1632 64 = true := by decide +kernel
theorem span_cost_20 : ∑ i∈Ico 1632 1696, anchorWord i = 6316287096 := by decide +kernel

theorem span_checked_21 : checkSpan anchor level choice 1696 17 = true := by decide +kernel
theorem span_cost_21 : ∑ i∈Ico 1696 1713, anchorWord i = 3606472245 := by decide +kernel

end OppermannP2.D9Terminal.H3491
