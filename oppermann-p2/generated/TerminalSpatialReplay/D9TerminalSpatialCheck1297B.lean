import TerminalSpatialReplay.D9TerminalSpatialInput1297

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1297

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 387 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 387 451, anchorWord i = 3857522191 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 451 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 451 515, anchorWord i = 7351188153 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 515 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 515 579, anchorWord i = 14410478770 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 579 41 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 579 620, anchorWord i = 16156357827 := by decide +kernel

end OppermannP2.D9Terminal.H1297
