import TerminalSpatialReplay.D9TerminalSpatialInput1301

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1301

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 131 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 131 195, anchorWord i = 2424888406 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 195 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 195 259, anchorWord i = 3855703392 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 259 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 259 323, anchorWord i = 7094343184 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 323 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 323 387, anchorWord i = 7137394537 := by decide +kernel

end OppermannP2.D9Terminal.H1301
