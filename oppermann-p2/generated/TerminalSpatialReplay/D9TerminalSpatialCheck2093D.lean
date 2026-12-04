import TerminalSpatialReplay.D9TerminalSpatialInput2093

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2093

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 979 35 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 979 1014, anchorWord i = 10484461038 := by decide +kernel

end OppermannP2.D9Terminal.H2093
