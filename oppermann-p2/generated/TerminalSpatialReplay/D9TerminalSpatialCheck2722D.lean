import TerminalSpatialReplay.D9TerminalSpatialInput2722

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2722

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1043 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1043 1107, anchorWord i = 1638152383 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1107 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1107 1171, anchorWord i = 2541020364 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1171 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1171 1235, anchorWord i = 3779071384 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1235 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1235 1299, anchorWord i = 6798096831 := by decide +kernel

end OppermannP2.D9Terminal.H2722
