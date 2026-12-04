import FiveObservedChunk2390
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2390

private theorem accepted2342 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2390.limits 2342 8 = true :=
  fiveReceiptTrue%

private theorem accepted2350 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2390.limits 2350 8 = true :=
  fiveReceiptTrue%

private theorem accepted2358 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2390.limits 2358 8 = true :=
  fiveReceiptTrue%

private theorem accepted2366 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2390.limits 2366 8 = true :=
  fiveReceiptTrue%

private theorem accepted2374 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2390.limits 2374 8 = true :=
  fiveReceiptTrue%

private theorem accepted2382 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2390.limits 2382 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2390.limits 2342 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 2342) (mid := 2366) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 2342) (mid := 2350) (left := 8) (right := 16) (length := 24) rfl rfl accepted2342 (CeilingBank.checkDenseRange_append (first := 2350) (mid := 2358) (left := 8) (right := 8) (length := 16) rfl rfl accepted2350 accepted2358)) (CeilingBank.checkDenseRange_append (first := 2366) (mid := 2374) (left := 8) (right := 16) (length := 24) rfl rfl accepted2366 (CeilingBank.checkDenseRange_append (first := 2374) (mid := 2382) (left := 8) (right := 8) (length := 16) rfl rfl accepted2374 accepted2382)))

theorem segment : ObservedSegment LimitArchive.limits 2342 2390 FivePackedReplay.Through2344.initial FivePackedReplay.Through2390.ending :=
  FiveObservedChunk2390.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk2390
