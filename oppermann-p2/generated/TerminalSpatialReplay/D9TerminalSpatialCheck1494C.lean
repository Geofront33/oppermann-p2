import TerminalSpatialReplay.D9TerminalSpatialInput1494

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1494

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 663 55 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 663 718, anchorWord i = 65455438417 := by decide +kernel

end OppermannP2.D9Terminal.H1494
