import TerminalSpatialReplay.D9TerminalSpatialInput1907

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1907

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 192 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 192 256, anchorWord i = 858730061 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 256 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 256 320, anchorWord i = 1055849105 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 320 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 320 384, anchorWord i = 2159242423 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 384 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 384 448, anchorWord i = 3775316104 := by decide +kernel

end OppermannP2.D9Terminal.H1907
