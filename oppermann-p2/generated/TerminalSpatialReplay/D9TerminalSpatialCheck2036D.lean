import TerminalSpatialReplay.D9TerminalSpatialInput2036

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2036

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 973 12 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 973 985, anchorWord i = 4700610807 := by decide +kernel

end OppermannP2.D9Terminal.H2036
