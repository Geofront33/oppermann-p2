import TerminalSpatialReplay.D9TerminalSpatialInput1595

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1595

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 671 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 671 735, anchorWord i = 17528321610 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 735 26 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 735 761, anchorWord i = 19120201932 := by decide +kernel

end OppermannP2.D9Terminal.H1595
