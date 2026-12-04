import TerminalSpatialReplay.D9TerminalSpatialInput2123

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2123

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 726 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 726 790, anchorWord i = 2568064401 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 790 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 790 854, anchorWord i = 2970418301 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 854 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 854 918, anchorWord i = 4114638789 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 918 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 918 982, anchorWord i = 7231096854 := by decide +kernel

end OppermannP2.D9Terminal.H2123
