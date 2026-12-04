import TerminalSpatialReplay.D9TerminalSpatialInput2677

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2677

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 526 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 526 590, anchorWord i = 1539986713 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 590 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 590 654, anchorWord i = 2219860681 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 654 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 654 718, anchorWord i = 3027884040 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 718 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 718 782, anchorWord i = 2496634485 := by decide +kernel

end OppermannP2.D9Terminal.H2677
