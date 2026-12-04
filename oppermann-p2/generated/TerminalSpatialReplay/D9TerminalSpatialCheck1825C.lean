import TerminalSpatialReplay.D9TerminalSpatialInput1825

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1825

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 696 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 696 760, anchorWord i = 2337623658 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 760 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 760 824, anchorWord i = 7160639460 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 824 58 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 824 882, anchorWord i = 14069191180 := by decide +kernel

end OppermannP2.D9Terminal.H1825
