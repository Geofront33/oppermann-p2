import OppermannP2.Analytic.D9TerminalSpatialInput1860

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1860

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 699 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 699 763, anchorWord i = 4094091531 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 763 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 763 827, anchorWord i = 6801307683 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 827 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 827 891, anchorWord i = 14819228933 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 891 6 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 891 897, anchorWord i = 2638304537 := by decide +kernel

end OppermannP2.D9Terminal.H1860
