import TerminalSpatialReplay.D9TerminalSpatialInput2283

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2283

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 998 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 998 1062, anchorWord i = 6660179179 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1062 47 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1062 1109, anchorWord i = 11563212209 := by decide +kernel

end OppermannP2.D9Terminal.H2283
