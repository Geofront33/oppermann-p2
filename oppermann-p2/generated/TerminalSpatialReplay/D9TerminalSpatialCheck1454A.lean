import TerminalSpatialReplay.D9TerminalSpatialInput1454

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1454

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 146 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 146 210, anchorWord i = 1849150226 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 210 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 210 274, anchorWord i = 5432597551 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 274 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 274 338, anchorWord i = 10809990467 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 338 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 338 402, anchorWord i = 16514276575 := by decide +kernel

end OppermannP2.D9Terminal.H1454
