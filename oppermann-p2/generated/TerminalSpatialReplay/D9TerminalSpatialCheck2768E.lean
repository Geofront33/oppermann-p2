import TerminalSpatialReplay.D9TerminalSpatialInput2768

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2768

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1303 48 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1303 1351, anchorWord i = 9539759839 := by decide +kernel

end OppermannP2.D9Terminal.H2768
