import TerminalSpatialReplay.D9TerminalSpatialInput2966

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2966

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1323 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1323 1387, anchorWord i = 4365842583 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1387 63 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1387 1450, anchorWord i = 10262950627 := by decide +kernel

end OppermannP2.D9Terminal.H2966
