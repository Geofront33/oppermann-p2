import TerminalSpatialReplay.D9TerminalSpatialInput3364

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3364

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_20 : checkSpan anchor level choice 1619 30 = true := by decide +kernel
theorem span_cost_20 : ∑ i∈Ico 1619 1649, anchorWord i = 5948118026 := by decide +kernel

end OppermannP2.D9Terminal.H3364
