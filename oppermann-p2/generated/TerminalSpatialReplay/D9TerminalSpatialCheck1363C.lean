import TerminalSpatialReplay.D9TerminalSpatialInput1363

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1363

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 649 4 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 649 653, anchorWord i = 5563034564 := by decide +kernel

end OppermannP2.D9Terminal.H1363
