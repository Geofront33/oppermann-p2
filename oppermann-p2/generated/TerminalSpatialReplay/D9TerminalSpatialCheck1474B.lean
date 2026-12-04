import TerminalSpatialReplay.D9TerminalSpatialInput1474

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1474

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 404 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 404 468, anchorWord i = 11924486882 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 468 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 468 532, anchorWord i = 11406464656 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 532 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 532 596, anchorWord i = 13779781910 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 596 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 596 660, anchorWord i = 20877773232 := by decide +kernel

end OppermannP2.D9Terminal.H1474
