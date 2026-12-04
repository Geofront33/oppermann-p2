import TerminalSpatialReplay.D9TerminalSpatialInput3019

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3019

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1329 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1329 1393, anchorWord i = 3566193504 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1393 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1393 1457, anchorWord i = 7135711647 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1457 20 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1457 1477, anchorWord i = 4914382307 := by decide +kernel

end OppermannP2.D9Terminal.H3019
