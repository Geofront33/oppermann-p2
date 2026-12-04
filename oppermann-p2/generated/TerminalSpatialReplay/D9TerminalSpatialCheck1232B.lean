import TerminalSpatialReplay.D9TerminalSpatialInput1232

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1232

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 391 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 391 455, anchorWord i = 4201881276 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 455 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 455 519, anchorWord i = 5469481521 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 519 59 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 519 578, anchorWord i = 12248150099 := by decide +kernel

end OppermannP2.D9Terminal.H1232
