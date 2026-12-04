import TerminalSpatialReplay.D9TerminalSpatialInput2318

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2318

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 746 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 746 810, anchorWord i = 2881229592 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 810 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 810 874, anchorWord i = 1950714145 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 874 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 874 938, anchorWord i = 2549367158 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 938 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 938 1002, anchorWord i = 3580021255 := by decide +kernel

end OppermannP2.D9Terminal.H2318
