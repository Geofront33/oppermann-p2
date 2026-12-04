import TerminalSpatialReplay.D9TerminalSpatialInput2816

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2816

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 796 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 796 860, anchorWord i = 2081370239 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 860 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 860 924, anchorWord i = 1976959187 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 924 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 924 988, anchorWord i = 1852961997 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 988 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 988 1052, anchorWord i = 1272271553 := by decide +kernel

end OppermannP2.D9Terminal.H2816
