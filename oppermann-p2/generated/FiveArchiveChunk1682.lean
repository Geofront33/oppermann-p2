import FiveObservedChunk1682
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk1682

private theorem accepted1634 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1682.limits 1634 8 = true :=
  fiveReceiptTrue%

private theorem accepted1642 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1682.limits 1642 8 = true :=
  fiveReceiptTrue%

private theorem accepted1650 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1682.limits 1650 8 = true :=
  fiveReceiptTrue%

private theorem accepted1658 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1682.limits 1658 8 = true :=
  fiveReceiptTrue%

private theorem accepted1666 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1682.limits 1666 8 = true :=
  fiveReceiptTrue%

private theorem accepted1674 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1682.limits 1674 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1682.limits 1634 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1634) (mid := 1658) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1634) (mid := 1642) (left := 8) (right := 16) (length := 24) rfl rfl accepted1634 (CeilingBank.checkDenseRange_append (first := 1642) (mid := 1650) (left := 8) (right := 8) (length := 16) rfl rfl accepted1642 accepted1650)) (CeilingBank.checkDenseRange_append (first := 1658) (mid := 1666) (left := 8) (right := 16) (length := 24) rfl rfl accepted1658 (CeilingBank.checkDenseRange_append (first := 1666) (mid := 1674) (left := 8) (right := 8) (length := 16) rfl rfl accepted1666 accepted1674)))

theorem segment : ObservedSegment LimitArchive.limits 1634 1682 FivePackedReplay.Through1636.initial FivePackedReplay.Through1682.ending :=
  FiveObservedChunk1682.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk1682
