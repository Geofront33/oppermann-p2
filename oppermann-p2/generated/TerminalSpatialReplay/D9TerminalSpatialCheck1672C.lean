import TerminalSpatialReplay.D9TerminalSpatialInput1672

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1672

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 680 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 680 744, anchorWord i = 20042413600 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 744 63 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 744 807, anchorWord i = 44360058135 := by decide +kernel

end OppermannP2.D9Terminal.H1672
