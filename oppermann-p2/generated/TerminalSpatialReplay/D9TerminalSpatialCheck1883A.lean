import TerminalSpatialReplay.D9TerminalSpatialInput1883

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1883

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 190 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 190 254, anchorWord i = 857345866 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 254 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 254 318, anchorWord i = 1150322608 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 318 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 318 382, anchorWord i = 2269196142 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 382 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 382 446, anchorWord i = 3994832651 := by decide +kernel

end OppermannP2.D9Terminal.H1883
