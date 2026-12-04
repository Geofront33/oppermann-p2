import TerminalSpatialReplay.D9TerminalSpatialInput3303

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3303

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1357 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1357 1421, anchorWord i = 1781746566 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1421 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1421 1485, anchorWord i = 2393080376 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1485 64 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1485 1549, anchorWord i = 3622236322 := by decide +kernel

theorem span_checked_19 : checkSpan anchor level choice 1549 64 = true := by decide +kernel
theorem span_cost_19 : ∑ i∈Ico 1549 1613, anchorWord i = 8363204872 := by decide +kernel

end OppermannP2.D9Terminal.H3303
