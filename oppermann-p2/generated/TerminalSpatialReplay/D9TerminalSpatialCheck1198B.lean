import TerminalSpatialReplay.D9TerminalSpatialInput1198

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1198

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 386 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 386 450, anchorWord i = 5008369262 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 450 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 450 514, anchorWord i = 6227115595 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 514 47 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 514 561, anchorWord i = 10499091784 := by decide +kernel

end OppermannP2.D9Terminal.H1198
