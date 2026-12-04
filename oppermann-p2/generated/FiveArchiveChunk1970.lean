import FiveObservedChunk1970
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk1970

private theorem accepted1922 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1970.limits 1922 8 = true :=
  fiveReceiptTrue%

private theorem accepted1930 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1970.limits 1930 8 = true :=
  fiveReceiptTrue%

private theorem accepted1938 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1970.limits 1938 8 = true :=
  fiveReceiptTrue%

private theorem accepted1946 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1970.limits 1946 8 = true :=
  fiveReceiptTrue%

private theorem accepted1954 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1970.limits 1954 8 = true :=
  fiveReceiptTrue%

private theorem accepted1962 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1970.limits 1962 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1970.limits 1922 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1922) (mid := 1946) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1922) (mid := 1930) (left := 8) (right := 16) (length := 24) rfl rfl accepted1922 (CeilingBank.checkDenseRange_append (first := 1930) (mid := 1938) (left := 8) (right := 8) (length := 16) rfl rfl accepted1930 accepted1938)) (CeilingBank.checkDenseRange_append (first := 1946) (mid := 1954) (left := 8) (right := 16) (length := 24) rfl rfl accepted1946 (CeilingBank.checkDenseRange_append (first := 1954) (mid := 1962) (left := 8) (right := 8) (length := 16) rfl rfl accepted1954 accepted1962)))

theorem segment : ObservedSegment LimitArchive.limits 1922 1970 FivePackedReplay.Through1924.initial FivePackedReplay.Through1970.ending :=
  FiveObservedChunk1970.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk1970
