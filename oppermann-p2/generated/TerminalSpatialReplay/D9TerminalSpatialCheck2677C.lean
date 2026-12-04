import TerminalSpatialReplay.D9TerminalSpatialInput2677

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2677

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 782 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 782 846, anchorWord i = 2222584193 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 846 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 846 910, anchorWord i = 2159100219 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 910 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 910 974, anchorWord i = 1736060760 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 974 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 974 1038, anchorWord i = 1875637438 := by decide +kernel

end OppermannP2.D9Terminal.H2677
