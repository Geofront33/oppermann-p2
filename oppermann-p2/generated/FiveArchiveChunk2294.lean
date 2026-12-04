import FiveObservedChunk2294
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2294

private theorem accepted2246 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2294.limits 2246 8 = true :=
  fiveReceiptTrue%

private theorem accepted2254 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2294.limits 2254 8 = true :=
  fiveReceiptTrue%

private theorem accepted2262 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2294.limits 2262 8 = true :=
  fiveReceiptTrue%

private theorem accepted2270 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2294.limits 2270 8 = true :=
  fiveReceiptTrue%

private theorem accepted2278 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2294.limits 2278 8 = true :=
  fiveReceiptTrue%

private theorem accepted2286 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2294.limits 2286 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2294.limits 2246 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 2246) (mid := 2270) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 2246) (mid := 2254) (left := 8) (right := 16) (length := 24) rfl rfl accepted2246 (CeilingBank.checkDenseRange_append (first := 2254) (mid := 2262) (left := 8) (right := 8) (length := 16) rfl rfl accepted2254 accepted2262)) (CeilingBank.checkDenseRange_append (first := 2270) (mid := 2278) (left := 8) (right := 16) (length := 24) rfl rfl accepted2270 (CeilingBank.checkDenseRange_append (first := 2278) (mid := 2286) (left := 8) (right := 8) (length := 16) rfl rfl accepted2278 accepted2286)))

theorem segment : ObservedSegment LimitArchive.limits 2246 2294 FivePackedReplay.Through2248.initial FivePackedReplay.Through2294.ending :=
  FiveObservedChunk2294.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk2294
