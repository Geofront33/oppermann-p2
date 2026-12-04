import TerminalSpatialReplay.D9TerminalSpatialInput3364

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H3364

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 595 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 595 659, anchorWord i = 682301091 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 659 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 659 723, anchorWord i = 928589760 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 723 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 723 787, anchorWord i = 1226553592 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 787 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 787 851, anchorWord i = 1683497390 := by decide +kernel

end OppermannP2.D9Terminal.H3364
