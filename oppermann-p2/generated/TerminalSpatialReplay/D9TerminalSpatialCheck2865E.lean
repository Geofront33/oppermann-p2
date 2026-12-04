import TerminalSpatialReplay.D9TerminalSpatialInput2865

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2865

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1313 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1313 1377, anchorWord i = 7042255769 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1377 23 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1377 1400, anchorWord i = 5693160697 := by decide +kernel

end OppermannP2.D9Terminal.H2865
