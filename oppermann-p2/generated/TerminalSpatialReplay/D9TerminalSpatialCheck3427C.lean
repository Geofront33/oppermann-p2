import TerminalSpatialReplay.D9TerminalSpatialInput3427

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3427

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 858 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 858 922, anchorWord i = 1822315383 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 922 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 922 986, anchorWord i = 1593076209 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 986 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 986 1050, anchorWord i = 1376528590 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 1050 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 1050 1114, anchorWord i = 1319789908 := by decide +kernel

end OppermannP2.D9Terminal.H3427
