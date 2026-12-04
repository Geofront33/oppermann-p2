import TerminalSpatialReplay.D9TerminalSpatialInput2768

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2768

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1047 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1047 1111, anchorWord i = 1818711900 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1111 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1111 1175, anchorWord i = 2135040197 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1175 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1175 1239, anchorWord i = 3271466949 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1239 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1239 1303, anchorWord i = 5335196275 := by decide +kernel

end OppermannP2.D9Terminal.H2768
