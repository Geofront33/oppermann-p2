import FiveObservedChunk2342
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2342

private theorem accepted2294 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2342.limits 2294 8 = true :=
  fiveReceiptTrue%

private theorem accepted2302 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2342.limits 2302 8 = true :=
  fiveReceiptTrue%

private theorem accepted2310 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2342.limits 2310 8 = true :=
  fiveReceiptTrue%

private theorem accepted2318 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2342.limits 2318 8 = true :=
  fiveReceiptTrue%

private theorem accepted2326 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2342.limits 2326 8 = true :=
  fiveReceiptTrue%

private theorem accepted2334 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2342.limits 2334 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2342.limits 2294 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 2294) (mid := 2318) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 2294) (mid := 2302) (left := 8) (right := 16) (length := 24) rfl rfl accepted2294 (CeilingBank.checkDenseRange_append (first := 2302) (mid := 2310) (left := 8) (right := 8) (length := 16) rfl rfl accepted2302 accepted2310)) (CeilingBank.checkDenseRange_append (first := 2318) (mid := 2326) (left := 8) (right := 16) (length := 24) rfl rfl accepted2318 (CeilingBank.checkDenseRange_append (first := 2326) (mid := 2334) (left := 8) (right := 8) (length := 16) rfl rfl accepted2326 accepted2334)))

theorem segment : ObservedSegment LimitArchive.limits 2294 2342 FivePackedReplay.Through2296.initial FivePackedReplay.Through2342.ending :=
  FiveObservedChunk2342.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk2342
