import OppermannP2.Analytic.D9TerminalSpatialWords1837

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9TerminalFirst

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checked_8 : checkSpan 697 64 = true := by decide +kernel
theorem cost_8 : ∑ i∈Ico 697 761, spatialWord i = 4193690538 := by decide +kernel

theorem checked_9 : checkSpan 761 64 = true := by decide +kernel
theorem cost_9 : ∑ i∈Ico 761 825, spatialWord i = 7540185133 := by decide +kernel

theorem checked_10 : checkSpan 825 61 = true := by decide +kernel
theorem cost_10 : ∑ i∈Ico 825 886, spatialWord i = 16917167461 := by decide +kernel

end OppermannP2.D9TerminalFirst
