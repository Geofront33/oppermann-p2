import TerminalSpatialReplay.D9TerminalSpatialInput3128

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3128

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1084 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1084 1148, anchorWord i = 1128312103 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1148 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1148 1212, anchorWord i = 1382890367 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1212 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1212 1276, anchorWord i = 1260336519 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1276 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1276 1340, anchorWord i = 1841621228 := by decide +kernel

end OppermannP2.D9Terminal.H3128
