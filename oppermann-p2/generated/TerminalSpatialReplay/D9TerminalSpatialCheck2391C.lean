import TerminalSpatialReplay.D9TerminalSpatialInput2391

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace OppermannP2.D9Terminal.H2391

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem span_checked_8 : checkSpan anchor level choice 753 64 = true := by decide +kernel
theorem span_cost_8 : ∑ i∈Ico 753 817, anchorWord i = 2644442222 := by decide +kernel

theorem span_checked_9 : checkSpan anchor level choice 817 64 = true := by decide +kernel
theorem span_cost_9 : ∑ i∈Ico 817 881, anchorWord i = 2028107266 := by decide +kernel

theorem span_checked_10 : checkSpan anchor level choice 881 64 = true := by decide +kernel
theorem span_cost_10 : ∑ i∈Ico 881 945, anchorWord i = 2278415865 := by decide +kernel

theorem span_checked_11 : checkSpan anchor level choice 945 64 = true := by decide +kernel
theorem span_cost_11 : ∑ i∈Ico 945 1009, anchorWord i = 2564224017 := by decide +kernel

end OppermannP2.D9Terminal.H2391
