import TerminalSpatialReplay.D9TerminalSpatialInput2966

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2966

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_12 : checkSpan anchor level choice 1067 64 = true := by decide +kernel
theorem span_cost_12 : ∑ i∈Ico 1067 1131, anchorWord i = 1321769438 := by decide +kernel

theorem span_checked_13 : checkSpan anchor level choice 1131 64 = true := by decide +kernel
theorem span_cost_13 : ∑ i∈Ico 1131 1195, anchorWord i = 1548712767 := by decide +kernel

theorem span_checked_14 : checkSpan anchor level choice 1195 64 = true := by decide +kernel
theorem span_cost_14 : ∑ i∈Ico 1195 1259, anchorWord i = 1830478340 := by decide +kernel

theorem span_checked_15 : checkSpan anchor level choice 1259 64 = true := by decide +kernel
theorem span_cost_15 : ∑ i∈Ico 1259 1323, anchorWord i = 2829584248 := by decide +kernel

end OppermannP2.D9Terminal.H2966
