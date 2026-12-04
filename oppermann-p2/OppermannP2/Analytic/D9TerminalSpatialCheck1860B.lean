import OppermannP2.Analytic.D9TerminalSpatialInput1860

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H1860

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_4 : checkSpan anchor level choice 443 64 = true := by decide +kernel
theorem span_cost_4 : ∑ i∈Ico 443 507, anchorWord i = 6271923446 := by decide +kernel

theorem span_checked_5 : checkSpan anchor level choice 507 64 = true := by decide +kernel
theorem span_cost_5 : ∑ i∈Ico 507 571, anchorWord i = 4996982746 := by decide +kernel

theorem span_checked_6 : checkSpan anchor level choice 571 64 = true := by decide +kernel
theorem span_cost_6 : ∑ i∈Ico 571 635, anchorWord i = 4481113521 := by decide +kernel

theorem span_checked_7 : checkSpan anchor level choice 635 64 = true := by decide +kernel
theorem span_cost_7 : ∑ i∈Ico 635 699, anchorWord i = 3526642380 := by decide +kernel

end OppermannP2.D9Terminal.H1860
