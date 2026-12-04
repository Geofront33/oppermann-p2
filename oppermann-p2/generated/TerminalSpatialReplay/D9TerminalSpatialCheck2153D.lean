import TerminalSpatialReplay.D9TerminalSpatialInput2153

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2153

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 985 59 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 985 1044, anchorWord i = 14069910842 := by decide +kernel

end OppermannP2.D9Terminal.H2153
