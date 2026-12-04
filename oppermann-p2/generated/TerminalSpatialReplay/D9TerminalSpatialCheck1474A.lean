import TerminalSpatialReplay.D9TerminalSpatialInput1474

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1474

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 148 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 148 212, anchorWord i = 1595030882 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 212 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 212 276, anchorWord i = 4563229082 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 276 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 276 340, anchorWord i = 9366697405 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 340 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 340 404, anchorWord i = 14004294003 := by decide +kernel

end OppermannP2.D9Terminal.H1474
