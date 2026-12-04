import TerminalSpatialReplay.D9TerminalSpatialInput2865

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2865

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 545 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 545 609, anchorWord i = 1137274540 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 609 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 609 673, anchorWord i = 1705550217 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 673 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 673 737, anchorWord i = 2334747883 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 737 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 737 801, anchorWord i = 2514583031 := by decide +kernel

end OppermannP2.D9Terminal.H2865
