import FiveObservedChunk2428
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2428

private theorem accepted2390 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2428.limits 2390 8 = true :=
  fiveReceiptTrue%

private theorem accepted2398 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2428.limits 2398 8 = true :=
  fiveReceiptTrue%

private theorem accepted2406 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2428.limits 2406 8 = true :=
  fiveReceiptTrue%

private theorem accepted2414 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2428.limits 2414 8 = true :=
  fiveReceiptTrue%

private theorem accepted2422 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2428.limits 2422 6 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2428.limits 2390 38 = true :=
  (CeilingBank.checkDenseRange_append (first := 2390) (mid := 2406) (left := 16) (right := 22) (length := 38) rfl rfl (CeilingBank.checkDenseRange_append (first := 2390) (mid := 2398) (left := 8) (right := 8) (length := 16) rfl rfl accepted2390 accepted2398) (CeilingBank.checkDenseRange_append (first := 2406) (mid := 2414) (left := 8) (right := 14) (length := 22) rfl rfl accepted2406 (CeilingBank.checkDenseRange_append (first := 2414) (mid := 2422) (left := 8) (right := 6) (length := 14) rfl rfl accepted2414 accepted2422)))

theorem segment : ObservedSegment LimitArchive.limits 2390 2428 FivePackedReplay.Through2392.initial FivePackedReplay.Through2428.ending :=
  FiveObservedChunk2428.segment.useCeilingBank (length := 38) rfl checked

end FiveArchiveChunk2428
