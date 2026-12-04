import TerminalSpatialReplay.D9TerminalSpatialInput2816

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2816

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1308 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1308 1372, anchorWord i = 10292976180 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1372 3 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1372 1375, anchorWord i = 1016924581 := by decide +kernel

end OppermannP2.D9Terminal.H2816
