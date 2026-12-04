import FiveObservedChunk1826
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk1826

private theorem accepted1778 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1826.limits 1778 8 = true :=
  fiveReceiptTrue%

private theorem accepted1786 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1826.limits 1786 8 = true :=
  fiveReceiptTrue%

private theorem accepted1794 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1826.limits 1794 8 = true :=
  fiveReceiptTrue%

private theorem accepted1802 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1826.limits 1802 8 = true :=
  fiveReceiptTrue%

private theorem accepted1810 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1826.limits 1810 8 = true :=
  fiveReceiptTrue%

private theorem accepted1818 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1826.limits 1818 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1826.limits 1778 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1778) (mid := 1802) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1778) (mid := 1786) (left := 8) (right := 16) (length := 24) rfl rfl accepted1778 (CeilingBank.checkDenseRange_append (first := 1786) (mid := 1794) (left := 8) (right := 8) (length := 16) rfl rfl accepted1786 accepted1794)) (CeilingBank.checkDenseRange_append (first := 1802) (mid := 1810) (left := 8) (right := 16) (length := 24) rfl rfl accepted1802 (CeilingBank.checkDenseRange_append (first := 1810) (mid := 1818) (left := 8) (right := 8) (length := 16) rfl rfl accepted1810 accepted1818)))

theorem segment : ObservedSegment LimitArchive.limits 1778 1826 FivePackedReplay.Through1780.initial FivePackedReplay.Through1826.ending :=
  FiveObservedChunk1826.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk1826
