import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSharedLimitCheck
import OppermannP2.HalfTerminalFiveSharedTailInputs

/-! The common tail quotes use the corresponding ceilings from the compact archive. -/

namespace OppermannP2.HalfTerminalFive.LimitArchive

set_option Elab.async false
set_option maxRecDepth 95000
set_option exponentiation.threshold 200000000
set_option maxHeartbeats 0

namespace Wide

theorem checked : sharedLimitCheck bank 16 15474 SharedTailWide.stage SharedTailWide.ceiling 0 17663=true :=
  fiveSharedLimitCheck% bank, 16, 15474, SharedTailWide.stage, SharedTailWide.ceiling, 17663

noncomputable def tail : SharedTail limits 16 2135 :=
  sharedTailOfCheckedLimits bank 16 15474 17663 2135 SharedTailWide.stage SharedTailWide.ceiling
    (by decide) (by decide) (fun _ live => SharedTailWide.stage_bound live) checked

#print axioms checked
#print axioms tail

end Wide

namespace Narrow

theorem checked : sharedLimitCheck bank 4 13138 SharedTailNarrow.stage SharedTailNarrow.ceiling 0 19987=true :=
  fiveSharedLimitCheck% bank, 4, 13138, SharedTailNarrow.stage, SharedTailNarrow.ceiling, 19987

noncomputable def tail : SharedTail limits 4 2329 :=
  sharedTailOfCheckedLimits bank 4 13138 19987 2329 SharedTailNarrow.stage SharedTailNarrow.ceiling
    (by decide) (by decide) (fun _ live => SharedTailNarrow.stage_bound live) checked

#print axioms checked
#print axioms tail

end Narrow

end OppermannP2.HalfTerminalFive.LimitArchive
