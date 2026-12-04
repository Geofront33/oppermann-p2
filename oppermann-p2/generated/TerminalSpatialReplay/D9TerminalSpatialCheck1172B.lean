import TerminalSpatialReplay.D9TerminalSpatialInput1172

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1172

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 384 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 384 448, anchorWord i = 5152215592 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 448 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 448 512, anchorWord i = 7589182273 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 512 36 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 512 548, anchorWord i = 8945316951 := by decide +kernel

end OppermannP2.D9Terminal.H1172
