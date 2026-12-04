import TerminalSpatialReplay.D9TerminalSpatialInput2915

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2915

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1062 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1062 1126, anchorWord i = 1394942637 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1126 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1126 1190, anchorWord i = 1576853986 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1190 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1190 1254, anchorWord i = 2221247275 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1254 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1254 1318, anchorWord i = 3144772100 := by decide +kernel

end OppermannP2.D9Terminal.H2915
