import TerminalSpatialReplay.D9TerminalSpatialInput2722

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2722

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 531 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 531 595, anchorWord i = 1448797791 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 595 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 595 659, anchorWord i = 2107620100 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 659 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 659 723, anchorWord i = 2879177695 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 723 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 723 787, anchorWord i = 2515878241 := by decide +kernel

end OppermannP2.D9Terminal.H2722
