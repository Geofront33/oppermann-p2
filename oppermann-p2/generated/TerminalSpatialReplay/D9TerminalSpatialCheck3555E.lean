import TerminalSpatialReplay.D9TerminalSpatialInput3555

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3555

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1383 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1383 1447, anchorWord i = 870249827 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1447 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1447 1511, anchorWord i = 1321960052 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1511 64 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1511 1575, anchorWord i = 1877473752 := by decide +kernel

theorem span_checked_19 : checkSpan anchor level choice 1575 64 = true := by decide +kernel
theorem span_cost_19 : ∑ i∈Ico 1575 1639, anchorWord i = 2562694632 := by decide +kernel

end OppermannP2.D9Terminal.H3555
