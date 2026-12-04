import FiveObservedChunk1730
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk1730

private theorem accepted1682 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1730.limits 1682 8 = true :=
  fiveReceiptTrue%

private theorem accepted1690 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1730.limits 1690 8 = true :=
  fiveReceiptTrue%

private theorem accepted1698 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1730.limits 1698 8 = true :=
  fiveReceiptTrue%

private theorem accepted1706 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1730.limits 1706 8 = true :=
  fiveReceiptTrue%

private theorem accepted1714 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1730.limits 1714 8 = true :=
  fiveReceiptTrue%

private theorem accepted1722 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1730.limits 1722 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1730.limits 1682 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1682) (mid := 1706) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1682) (mid := 1690) (left := 8) (right := 16) (length := 24) rfl rfl accepted1682 (CeilingBank.checkDenseRange_append (first := 1690) (mid := 1698) (left := 8) (right := 8) (length := 16) rfl rfl accepted1690 accepted1698)) (CeilingBank.checkDenseRange_append (first := 1706) (mid := 1714) (left := 8) (right := 16) (length := 24) rfl rfl accepted1706 (CeilingBank.checkDenseRange_append (first := 1714) (mid := 1722) (left := 8) (right := 8) (length := 16) rfl rfl accepted1714 accepted1722)))

theorem segment : ObservedSegment LimitArchive.limits 1682 1730 FivePackedReplay.Through1684.initial FivePackedReplay.Through1730.ending :=
  FiveObservedChunk1730.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk1730
