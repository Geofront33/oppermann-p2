import TerminalSpatialReplay.D9TerminalSpatialInput1447

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1447

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 657 32 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 657 689, anchorWord i = 16584591514 := by decide +kernel

end OppermannP2.D9Terminal.H1447
