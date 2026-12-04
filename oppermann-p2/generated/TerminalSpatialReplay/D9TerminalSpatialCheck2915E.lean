import TerminalSpatialReplay.D9TerminalSpatialInput2915

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2915

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1318 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1318 1382, anchorWord i = 5349174877 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1382 43 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1382 1425, anchorWord i = 8507743918 := by decide +kernel

end OppermannP2.D9Terminal.H2915
