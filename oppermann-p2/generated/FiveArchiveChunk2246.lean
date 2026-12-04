import FiveObservedChunk2246
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2246

private theorem accepted2210 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2246.limits 2210 8 = true :=
  fiveReceiptTrue%

private theorem accepted2218 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2246.limits 2218 8 = true :=
  fiveReceiptTrue%

private theorem accepted2226 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2246.limits 2226 8 = true :=
  fiveReceiptTrue%

private theorem accepted2234 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2246.limits 2234 8 = true :=
  fiveReceiptTrue%

private theorem accepted2242 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2246.limits 2242 4 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2246.limits 2210 36 = true :=
  (CeilingBank.checkDenseRange_append (first := 2210) (mid := 2226) (left := 16) (right := 20) (length := 36) rfl rfl (CeilingBank.checkDenseRange_append (first := 2210) (mid := 2218) (left := 8) (right := 8) (length := 16) rfl rfl accepted2210 accepted2218) (CeilingBank.checkDenseRange_append (first := 2226) (mid := 2234) (left := 8) (right := 12) (length := 20) rfl rfl accepted2226 (CeilingBank.checkDenseRange_append (first := 2234) (mid := 2242) (left := 8) (right := 4) (length := 12) rfl rfl accepted2234 accepted2242)))

theorem segment : ObservedSegment LimitArchive.limits 2210 2246 FivePackedReplay.Through2212.initial FivePackedReplay.Through2246.ending :=
  FiveObservedChunk2246.segment.useCeilingBank (length := 36) rfl checked

end FiveArchiveChunk2246
