import TerminalSpatialReplay.D9TerminalSpatialInput1170

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1170

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 384 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 384 448, anchorWord i = 5396135169 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 448 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 448 512, anchorWord i = 7148406135 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 512 35 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 512 547, anchorWord i = 9071710361 := by decide +kernel

end OppermannP2.D9Terminal.H1170
