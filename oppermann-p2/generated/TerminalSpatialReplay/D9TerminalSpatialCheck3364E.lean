import TerminalSpatialReplay.D9TerminalSpatialInput3364

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3364

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1363 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1363 1427, anchorWord i = 1444212679 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1427 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1427 1491, anchorWord i = 2110414915 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1491 64 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1491 1555, anchorWord i = 2954696174 := by decide +kernel

theorem span_checked_19 : checkSpan anchor level choice 1555 64 = true := by decide +kernel
theorem span_cost_19 : ∑ i∈Ico 1555 1619, anchorWord i = 5403512476 := by decide +kernel

end OppermannP2.D9Terminal.H3364
