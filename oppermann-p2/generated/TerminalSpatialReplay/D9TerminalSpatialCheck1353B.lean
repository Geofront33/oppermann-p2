import TerminalSpatialReplay.D9TerminalSpatialInput1353

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1353

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 392 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 392 456, anchorWord i = 10064262679 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 456 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 456 520, anchorWord i = 7090290248 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 520 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 520 584, anchorWord i = 8815667349 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 584 60 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 584 644, anchorWord i = 27675114039 := by decide +kernel

end OppermannP2.D9Terminal.H1353
