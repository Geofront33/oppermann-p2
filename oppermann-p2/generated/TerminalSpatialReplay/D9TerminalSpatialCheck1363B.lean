import TerminalSpatialReplay.D9TerminalSpatialInput1363

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1363

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 393 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 393 457, anchorWord i = 12146428017 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 457 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 457 521, anchorWord i = 8327675344 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 521 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 521 585, anchorWord i = 8220068111 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 585 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 585 649, anchorWord i = 30539373609 := by decide +kernel

end OppermannP2.D9Terminal.H1363
