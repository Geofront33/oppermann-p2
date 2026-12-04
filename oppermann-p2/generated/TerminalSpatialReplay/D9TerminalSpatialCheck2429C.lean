import TerminalSpatialReplay.D9TerminalSpatialInput2429

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2429

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 757 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 757 821, anchorWord i = 2587390660 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 821 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 821 885, anchorWord i = 2084545950 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 885 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 885 949, anchorWord i = 1949822751 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 949 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 949 1013, anchorWord i = 2441046462 := by decide +kernel

end OppermannP2.D9Terminal.H2429
