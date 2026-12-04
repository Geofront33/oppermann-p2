import TerminalSpatialReplay.D9TerminalSpatialInput2249

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2249

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 995 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 995 1059, anchorWord i = 7951181337 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1059 33 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1059 1092, anchorWord i = 9320118259 := by decide +kernel

end OppermannP2.D9Terminal.H2249
