import TerminalSpatialReplay.D9TerminalSpatialInput1285

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1285

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 129 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 129 193, anchorWord i = 1829958166 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 193 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 193 257, anchorWord i = 4456058543 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 257 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 257 321, anchorWord i = 8079932668 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 321 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 321 385, anchorWord i = 7429733371 := by decide +kernel

end OppermannP2.D9Terminal.H1285
