import TerminalSpatialReplay.D9TerminalSpatialInput2507

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2507

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_0 : checkSpan anchor level choice 253 64 = true := by decide +kernel
theorem span_cost_0 : ∑ i∈Ico 253 317, anchorWord i = 524001864 := by decide +kernel

theorem span_checked_1 : checkSpan anchor level choice 317 64 = true := by decide +kernel
theorem span_cost_1 : ∑ i∈Ico 317 381, anchorWord i = 451550236 := by decide +kernel

theorem span_checked_2 : checkSpan anchor level choice 381 64 = true := by decide +kernel
theorem span_cost_2 : ∑ i∈Ico 381 445, anchorWord i = 787411836 := by decide +kernel

theorem span_checked_3 : checkSpan anchor level choice 445 64 = true := by decide +kernel
theorem span_cost_3 : ∑ i∈Ico 445 509, anchorWord i = 1289883434 := by decide +kernel

end OppermannP2.D9Terminal.H2507
