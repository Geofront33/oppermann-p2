import FiveObservedChunk2018
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2018

private theorem accepted1970 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2018.limits 1970 8 = true :=
  fiveReceiptTrue%

private theorem accepted1978 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2018.limits 1978 8 = true :=
  fiveReceiptTrue%

private theorem accepted1986 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2018.limits 1986 8 = true :=
  fiveReceiptTrue%

private theorem accepted1994 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2018.limits 1994 8 = true :=
  fiveReceiptTrue%

private theorem accepted2002 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2018.limits 2002 8 = true :=
  fiveReceiptTrue%

private theorem accepted2010 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2018.limits 2010 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2018.limits 1970 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1970) (mid := 1994) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1970) (mid := 1978) (left := 8) (right := 16) (length := 24) rfl rfl accepted1970 (CeilingBank.checkDenseRange_append (first := 1978) (mid := 1986) (left := 8) (right := 8) (length := 16) rfl rfl accepted1978 accepted1986)) (CeilingBank.checkDenseRange_append (first := 1994) (mid := 2002) (left := 8) (right := 16) (length := 24) rfl rfl accepted1994 (CeilingBank.checkDenseRange_append (first := 2002) (mid := 2010) (left := 8) (right := 8) (length := 16) rfl rfl accepted2002 accepted2010)))

theorem segment : ObservedSegment LimitArchive.limits 1970 2018 FivePackedReplay.Through1972.initial FivePackedReplay.Through2018.ending :=
  FiveObservedChunk2018.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk2018
