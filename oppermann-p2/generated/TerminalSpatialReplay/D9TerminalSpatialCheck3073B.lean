import TerminalSpatialReplay.D9TerminalSpatialInput3073

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3073

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 566 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 566 630, anchorWord i = 908422784 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 630 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 630 694, anchorWord i = 1258218894 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 694 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 694 758, anchorWord i = 1784950285 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 758 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 758 822, anchorWord i = 2239318145 := by decide +kernel

end OppermannP2.D9Terminal.H3073
