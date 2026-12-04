import TerminalSpatialReplay.D9TerminalSpatialInput3073

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3073

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1078 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1078 1142, anchorWord i = 1055934483 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1142 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1142 1206, anchorWord i = 1603018120 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1206 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1206 1270, anchorWord i = 1333687781 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1270 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1270 1334, anchorWord i = 2236323319 := by decide +kernel

end OppermannP2.D9Terminal.H3073
