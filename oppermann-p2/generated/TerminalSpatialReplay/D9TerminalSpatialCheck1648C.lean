import TerminalSpatialReplay.D9TerminalSpatialInput1648

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1648

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 678 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 678 742, anchorWord i = 27054420775 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 742 53 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 742 795, anchorWord i = 42923713112 := by decide +kernel

end OppermannP2.D9Terminal.H1648
