import TerminalSpatialReplay.D9TerminalSpatialInput1474

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1474

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 660 48 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 660 708, anchorWord i = 52711028175 := by decide +kernel

end OppermannP2.D9Terminal.H1474
