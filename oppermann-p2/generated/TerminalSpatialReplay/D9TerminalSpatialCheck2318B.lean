import TerminalSpatialReplay.D9TerminalSpatialInput2318

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2318

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 490 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 490 554, anchorWord i = 2708405880 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 554 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 554 618, anchorWord i = 4022645769 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 618 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 618 682, anchorWord i = 3362307051 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 682 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 682 746, anchorWord i = 2937651604 := by decide +kernel

end OppermannP2.D9Terminal.H2318
