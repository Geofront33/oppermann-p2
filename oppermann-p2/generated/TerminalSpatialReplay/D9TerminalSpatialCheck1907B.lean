import TerminalSpatialReplay.D9TerminalSpatialInput1907

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1907

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 448 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 448 512, anchorWord i = 5783144512 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 512 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 512 576, anchorWord i = 4829065047 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 576 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 576 640, anchorWord i = 4345163802 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 640 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 640 704, anchorWord i = 3331757531 := by decide +kernel

end OppermannP2.D9Terminal.H1907
