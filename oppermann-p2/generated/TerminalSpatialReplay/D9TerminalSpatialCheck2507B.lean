import TerminalSpatialReplay.D9TerminalSpatialInput2507

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2507

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 509 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 509 573, anchorWord i = 1974477935 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 573 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 573 637, anchorWord i = 2973499078 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 637 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 637 701, anchorWord i = 3227060284 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 701 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 701 765, anchorWord i = 2632817064 := by decide +kernel

end OppermannP2.D9Terminal.H2507
