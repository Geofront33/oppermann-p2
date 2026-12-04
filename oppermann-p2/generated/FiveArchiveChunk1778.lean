import FiveObservedChunk1778
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk1778

private theorem accepted1730 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1778.limits 1730 8 = true :=
  fiveReceiptTrue%

private theorem accepted1738 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1778.limits 1738 8 = true :=
  fiveReceiptTrue%

private theorem accepted1746 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1778.limits 1746 8 = true :=
  fiveReceiptTrue%

private theorem accepted1754 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1778.limits 1754 8 = true :=
  fiveReceiptTrue%

private theorem accepted1762 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1778.limits 1762 8 = true :=
  fiveReceiptTrue%

private theorem accepted1770 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1778.limits 1770 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1778.limits 1730 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1730) (mid := 1754) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1730) (mid := 1738) (left := 8) (right := 16) (length := 24) rfl rfl accepted1730 (CeilingBank.checkDenseRange_append (first := 1738) (mid := 1746) (left := 8) (right := 8) (length := 16) rfl rfl accepted1738 accepted1746)) (CeilingBank.checkDenseRange_append (first := 1754) (mid := 1762) (left := 8) (right := 16) (length := 24) rfl rfl accepted1754 (CeilingBank.checkDenseRange_append (first := 1762) (mid := 1770) (left := 8) (right := 8) (length := 16) rfl rfl accepted1762 accepted1770)))

theorem segment : ObservedSegment LimitArchive.limits 1730 1778 FivePackedReplay.Through1732.initial FivePackedReplay.Through1778.ending :=
  FiveObservedChunk1778.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk1778
