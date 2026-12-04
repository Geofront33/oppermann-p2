import TerminalSpatialReplay.D9TerminalSpatialInput3427

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3427

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1114 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1114 1178, anchorWord i = 1277371377 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1178 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1178 1242, anchorWord i = 1063694428 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1242 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1242 1306, anchorWord i = 881835865 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1306 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1306 1370, anchorWord i = 1028647701 := by decide +kernel

end OppermannP2.D9Terminal.H3427
