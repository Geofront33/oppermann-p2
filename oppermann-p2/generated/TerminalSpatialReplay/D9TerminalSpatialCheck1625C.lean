import TerminalSpatialReplay.D9TerminalSpatialInput1625

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1625

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 676 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 676 740, anchorWord i = 19118259570 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 740 44 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 740 784, anchorWord i = 40062891506 := by decide +kernel

end OppermannP2.D9Terminal.H1625
