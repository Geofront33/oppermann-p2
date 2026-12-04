import TerminalSpatialReplay.D9TerminalSpatialInput1259

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1259

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 138 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 138 202, anchorWord i = 2832775620 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 202 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 202 266, anchorWord i = 3576610612 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 266 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 266 330, anchorWord i = 5713397847 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 330 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 330 394, anchorWord i = 5724248283 := by decide +kernel

end OppermannP2.D9Terminal.H1259
