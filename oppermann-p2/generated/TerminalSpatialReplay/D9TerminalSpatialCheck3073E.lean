import TerminalSpatialReplay.D9TerminalSpatialInput3073

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3073

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_16 : checkSpan anchor level choice 1334 64 = true := by decide +kernel
theorem span_cost_16 : ∑ i∈Ico 1334 1398, anchorWord i = 2996546472 := by decide +kernel

theorem span_checked_17 : checkSpan anchor level choice 1398 64 = true := by decide +kernel
theorem span_cost_17 : ∑ i∈Ico 1398 1462, anchorWord i = 5220493596 := by decide +kernel

theorem span_checked_18 : checkSpan anchor level choice 1462 42 = true := by decide +kernel
theorem span_cost_18 : ∑ i∈Ico 1462 1504, anchorWord i = 8077184192 := by decide +kernel

end OppermannP2.D9Terminal.H3073
