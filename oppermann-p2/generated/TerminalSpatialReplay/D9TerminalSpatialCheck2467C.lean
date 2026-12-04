import TerminalSpatialReplay.D9TerminalSpatialInput2467

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2467

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 761 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 761 825, anchorWord i = 2574293576 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 825 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 825 889, anchorWord i = 2142427854 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 889 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 889 953, anchorWord i = 2053053296 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 953 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 953 1017, anchorWord i = 2088367735 := by decide +kernel

end OppermannP2.D9Terminal.H2467
