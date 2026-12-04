import TerminalSpatialReplay.D9TerminalSpatialInput2548

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2548

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 513 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 513 577, anchorWord i = 1804170154 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 577 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 577 641, anchorWord i = 2841838133 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 641 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 641 705, anchorWord i = 3206094257 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 705 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 705 769, anchorWord i = 2527438344 := by decide +kernel

end OppermannP2.D9Terminal.H2548
