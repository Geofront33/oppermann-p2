import TerminalSpatialReplay.D9TerminalSpatialInput2722

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2722

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1299 29 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1299 1328, anchorWord i = 7038152148 := by decide +kernel

end OppermannP2.D9Terminal.H2722
