import TerminalSpatialReplay.D9TerminalSpatialInput1825

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1825

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 184 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 184 248, anchorWord i = 854959187 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 248 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 248 312, anchorWord i = 1089689997 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 312 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 312 376, anchorWord i = 1951380955 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 376 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 376 440, anchorWord i = 3457045331 := by decide +kernel

end OppermannP2.D9Terminal.H1825
