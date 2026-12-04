import TerminalSpatialReplay.D9TerminalSpatialInput3427

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3427

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_20 : checkSpan anchor level choice 1626 55 = true := by decide +kernel
theorem span_cost_20 : ∑ i∈Ico 1626 1681, anchorWord i = 8084974097 := by decide +kernel

end OppermannP2.D9Terminal.H3427
