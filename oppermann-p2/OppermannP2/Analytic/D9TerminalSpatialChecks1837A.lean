import OppermannP2.Analytic.D9TerminalSpatialWords1837

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9TerminalFirst

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checked_0 : checkSpan 185 64 = true := by decide +kernel
theorem cost_0 : ∑ i∈Ico 185 249, spatialWord i = 875071763 := by decide +kernel

theorem checked_1 : checkSpan 249 64 = true := by decide +kernel
theorem cost_1 : ∑ i∈Ico 249 313, spatialWord i = 1216088556 := by decide +kernel

theorem checked_2 : checkSpan 313 64 = true := by decide +kernel
theorem cost_2 : ∑ i∈Ico 313 377, spatialWord i = 2480762019 := by decide +kernel

theorem checked_3 : checkSpan 377 64 = true := by decide +kernel
theorem cost_3 : ∑ i∈Ico 377 441, spatialWord i = 4422093529 := by decide +kernel

end OppermannP2.D9TerminalFirst
