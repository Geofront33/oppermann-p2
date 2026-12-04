import TerminalSpatialReplay.D9TerminalSpatialInput2064

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2064

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 208 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 208 272, anchorWord i = 708939365 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 272 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 272 336, anchorWord i = 840284254 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 336 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 336 400, anchorWord i = 1664399710 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 400 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 400 464, anchorWord i = 2717181781 := by decide +kernel

end OppermannP2.D9Terminal.H2064
