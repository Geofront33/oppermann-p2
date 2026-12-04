import TerminalSpatialReplay.D9TerminalSpatialInput1907

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1907

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 704 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 704 768, anchorWord i = 3954661749 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 768 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 768 832, anchorWord i = 5541130391 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 832 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 832 896, anchorWord i = 10582377769 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 896 25 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 896 921, anchorWord i = 9219403512 := by decide +kernel

end OppermannP2.D9Terminal.H1907
