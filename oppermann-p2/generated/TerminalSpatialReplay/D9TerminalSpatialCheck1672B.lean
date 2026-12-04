import TerminalSpatialReplay.D9TerminalSpatialInput1672

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1672

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 424 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 424 488, anchorWord i = 19206903669 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 488 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 488 552, anchorWord i = 18331408000 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 552 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 552 616, anchorWord i = 16478919985 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 616 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 616 680, anchorWord i = 8970429631 := by decide +kernel

end OppermannP2.D9Terminal.H1672
