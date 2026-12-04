import FiveObservedChunk2114
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2114

private theorem accepted2066 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2114.limits 2066 8 = true :=
  fiveReceiptTrue%

private theorem accepted2074 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2114.limits 2074 8 = true :=
  fiveReceiptTrue%

private theorem accepted2082 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2114.limits 2082 8 = true :=
  fiveReceiptTrue%

private theorem accepted2090 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2114.limits 2090 8 = true :=
  fiveReceiptTrue%

private theorem accepted2098 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2114.limits 2098 8 = true :=
  fiveReceiptTrue%

private theorem accepted2106 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2114.limits 2106 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2114.limits 2066 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 2066) (mid := 2090) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 2066) (mid := 2074) (left := 8) (right := 16) (length := 24) rfl rfl accepted2066 (CeilingBank.checkDenseRange_append (first := 2074) (mid := 2082) (left := 8) (right := 8) (length := 16) rfl rfl accepted2074 accepted2082)) (CeilingBank.checkDenseRange_append (first := 2090) (mid := 2098) (left := 8) (right := 16) (length := 24) rfl rfl accepted2090 (CeilingBank.checkDenseRange_append (first := 2098) (mid := 2106) (left := 8) (right := 8) (length := 16) rfl rfl accepted2098 accepted2106)))

theorem segment : ObservedSegment LimitArchive.limits 2066 2114 FivePackedReplay.Through2068.initial FivePackedReplay.Through2114.ending :=
  FiveObservedChunk2114.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk2114
