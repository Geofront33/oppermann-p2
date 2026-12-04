import TerminalSpatialReplay.D9TerminalSpatialInput2216

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2216

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 735 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 735 799, anchorWord i = 2700119284 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 799 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 799 863, anchorWord i = 2210629818 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 863 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 863 927, anchorWord i = 2951509947 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 927 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 927 991, anchorWord i = 5057888500 := by decide +kernel

end OppermannP2.D9Terminal.H2216
