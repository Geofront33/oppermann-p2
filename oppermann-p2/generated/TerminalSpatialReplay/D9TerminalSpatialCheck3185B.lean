import TerminalSpatialReplay.D9TerminalSpatialInput3185

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3185

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 577 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 577 641, anchorWord i = 783063250 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 641 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 641 705, anchorWord i = 1098168984 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 705 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 705 769, anchorWord i = 1514497652 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 769 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 769 833, anchorWord i = 2063704781 := by decide +kernel

end OppermannP2.D9Terminal.H3185
