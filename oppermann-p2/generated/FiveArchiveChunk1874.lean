import FiveObservedChunk1874
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk1874

private theorem accepted1826 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1874.limits 1826 8 = true :=
  fiveReceiptTrue%

private theorem accepted1834 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1874.limits 1834 8 = true :=
  fiveReceiptTrue%

private theorem accepted1842 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1874.limits 1842 8 = true :=
  fiveReceiptTrue%

private theorem accepted1850 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1874.limits 1850 8 = true :=
  fiveReceiptTrue%

private theorem accepted1858 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1874.limits 1858 8 = true :=
  fiveReceiptTrue%

private theorem accepted1866 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1874.limits 1866 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1874.limits 1826 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1826) (mid := 1850) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1826) (mid := 1834) (left := 8) (right := 16) (length := 24) rfl rfl accepted1826 (CeilingBank.checkDenseRange_append (first := 1834) (mid := 1842) (left := 8) (right := 8) (length := 16) rfl rfl accepted1834 accepted1842)) (CeilingBank.checkDenseRange_append (first := 1850) (mid := 1858) (left := 8) (right := 16) (length := 24) rfl rfl accepted1850 (CeilingBank.checkDenseRange_append (first := 1858) (mid := 1866) (left := 8) (right := 8) (length := 16) rfl rfl accepted1858 accepted1866)))

theorem segment : ObservedSegment LimitArchive.limits 1826 1874 FivePackedReplay.Through1828.initial FivePackedReplay.Through1874.ending :=
  FiveObservedChunk1874.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk1874
