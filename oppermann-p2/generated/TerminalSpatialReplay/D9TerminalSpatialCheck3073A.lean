import TerminalSpatialReplay.D9TerminalSpatialInput3073

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3073

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 310 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 310 374, anchorWord i = 325816968 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 374 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 374 438, anchorWord i = 342256243 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 438 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 438 502, anchorWord i = 363205999 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 502 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 502 566, anchorWord i = 633853117 := by decide +kernel

end OppermannP2.D9Terminal.H3073
