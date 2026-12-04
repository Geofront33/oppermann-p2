import TerminalSpatialReplay.D9TerminalSpatialInput2216

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2216

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 991 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 991 1055, anchorWord i = 9804960175 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1055 20 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1055 1075, anchorWord i = 6536188878 := by decide +kernel

end OppermannP2.D9Terminal.H2216
