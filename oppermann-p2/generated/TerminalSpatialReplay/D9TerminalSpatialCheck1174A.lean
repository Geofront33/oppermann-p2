import TerminalSpatialReplay.D9TerminalSpatialInput1174

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1174

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 128 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 128 192, anchorWord i = 2802101201 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 192 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 192 256, anchorWord i = 6847538786 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 256 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 256 320, anchorWord i = 9134335567 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 320 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 320 384, anchorWord i = 4521909447 := by decide +kernel

end OppermannP2.D9Terminal.H1174
