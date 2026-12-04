import TerminalSpatialReplay.D9TerminalSpatialInput1174

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1174

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 384 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 384 448, anchorWord i = 5461359691 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 448 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 448 512, anchorWord i = 7899030680 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 512 38 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 512 550, anchorWord i = 10206705121 := by decide +kernel

end OppermannP2.D9Terminal.H1174
