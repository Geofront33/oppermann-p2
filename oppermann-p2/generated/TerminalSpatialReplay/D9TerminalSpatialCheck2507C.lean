import TerminalSpatialReplay.D9TerminalSpatialInput2507

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2507

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 765 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 765 829, anchorWord i = 2474553428 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 829 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 829 893, anchorWord i = 2288812307 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 893 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 893 957, anchorWord i = 1829300160 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 957 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 957 1021, anchorWord i = 2121412820 := by decide +kernel

end OppermannP2.D9Terminal.H2507
