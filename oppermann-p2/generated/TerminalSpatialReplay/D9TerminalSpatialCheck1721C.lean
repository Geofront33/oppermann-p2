import TerminalSpatialReplay.D9TerminalSpatialInput1721

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1721

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 685 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 685 749, anchorWord i = 11958969207 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 749 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 749 813, anchorWord i = 24704389751 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 813 19 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 813 832, anchorWord i = 19456601084 := by decide +kernel

end OppermannP2.D9Terminal.H1721
