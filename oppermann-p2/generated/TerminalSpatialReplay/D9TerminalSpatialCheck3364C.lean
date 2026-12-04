import TerminalSpatialReplay.D9TerminalSpatialInput3364

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3364

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 851 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 851 915, anchorWord i = 1838643277 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 915 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 915 979, anchorWord i = 1538375248 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 979 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 979 1043, anchorWord i = 1412401310 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 1043 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 1043 1107, anchorWord i = 1394138952 := by decide +kernel

end OppermannP2.D9Terminal.H3364
