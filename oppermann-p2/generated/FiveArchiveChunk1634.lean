import FiveObservedChunk1634
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk1634

private theorem accepted1586 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1634.limits 1586 8 = true :=
  fiveReceiptTrue%

private theorem accepted1594 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1634.limits 1594 8 = true :=
  fiveReceiptTrue%

private theorem accepted1602 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1634.limits 1602 8 = true :=
  fiveReceiptTrue%

private theorem accepted1610 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1634.limits 1610 8 = true :=
  fiveReceiptTrue%

private theorem accepted1618 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1634.limits 1618 8 = true :=
  fiveReceiptTrue%

private theorem accepted1626 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1634.limits 1626 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1634.limits 1586 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1586) (mid := 1610) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1586) (mid := 1594) (left := 8) (right := 16) (length := 24) rfl rfl accepted1586 (CeilingBank.checkDenseRange_append (first := 1594) (mid := 1602) (left := 8) (right := 8) (length := 16) rfl rfl accepted1594 accepted1602)) (CeilingBank.checkDenseRange_append (first := 1610) (mid := 1618) (left := 8) (right := 16) (length := 24) rfl rfl accepted1610 (CeilingBank.checkDenseRange_append (first := 1618) (mid := 1626) (left := 8) (right := 8) (length := 16) rfl rfl accepted1618 accepted1626)))

theorem segment : ObservedSegment LimitArchive.limits 1586 1634 FivePackedReplay.Through1588.initial FivePackedReplay.Through1634.ending :=
  FiveObservedChunk1634.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk1634
