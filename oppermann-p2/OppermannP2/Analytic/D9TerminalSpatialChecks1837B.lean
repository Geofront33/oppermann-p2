import OppermannP2.Analytic.D9TerminalSpatialWords1837

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9TerminalFirst

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checked_4 : checkSpan 441 64 = true := by decide +kernel
theorem cost_4 : ∑ i∈Ico 441 505, spatialWord i = 6316476495 := by decide +kernel

theorem checked_5 : checkSpan 505 64 = true := by decide +kernel
theorem cost_5 : ∑ i∈Ico 505 569, spatialWord i = 4987420238 := by decide +kernel

theorem checked_6 : checkSpan 569 64 = true := by decide +kernel
theorem cost_6 : ∑ i∈Ico 569 633, spatialWord i = 4617477939 := by decide +kernel

theorem checked_7 : checkSpan 633 64 = true := by decide +kernel
theorem cost_7 : ∑ i∈Ico 633 697, spatialWord i = 3377696835 := by decide +kernel

end OppermannP2.D9TerminalFirst
