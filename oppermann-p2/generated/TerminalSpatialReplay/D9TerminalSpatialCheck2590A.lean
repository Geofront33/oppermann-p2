import TerminalSpatialReplay.D9TerminalSpatialInput2590

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2590

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 261 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 261 325, anchorWord i = 486257897 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 325 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 325 389, anchorWord i = 486286715 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 389 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 389 453, anchorWord i = 679517224 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 453 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 453 517, anchorWord i = 1171116343 := by decide +kernel

end OppermannP2.D9Terminal.H2590
