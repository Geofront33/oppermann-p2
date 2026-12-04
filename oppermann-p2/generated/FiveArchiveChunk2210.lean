import FiveObservedChunk2210
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2210

private theorem accepted2162 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2210.limits 2162 8 = true :=
  fiveReceiptTrue%

private theorem accepted2170 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2210.limits 2170 8 = true :=
  fiveReceiptTrue%

private theorem accepted2178 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2210.limits 2178 8 = true :=
  fiveReceiptTrue%

private theorem accepted2186 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2210.limits 2186 8 = true :=
  fiveReceiptTrue%

private theorem accepted2194 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2210.limits 2194 8 = true :=
  fiveReceiptTrue%

private theorem accepted2202 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2210.limits 2202 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2210.limits 2162 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 2162) (mid := 2186) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 2162) (mid := 2170) (left := 8) (right := 16) (length := 24) rfl rfl accepted2162 (CeilingBank.checkDenseRange_append (first := 2170) (mid := 2178) (left := 8) (right := 8) (length := 16) rfl rfl accepted2170 accepted2178)) (CeilingBank.checkDenseRange_append (first := 2186) (mid := 2194) (left := 8) (right := 16) (length := 24) rfl rfl accepted2186 (CeilingBank.checkDenseRange_append (first := 2194) (mid := 2202) (left := 8) (right := 8) (length := 16) rfl rfl accepted2194 accepted2202)))

theorem segment : ObservedSegment LimitArchive.limits 2162 2210 FivePackedReplay.Through2164.initial FivePackedReplay.Through2210.ending :=
  FiveObservedChunk2210.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk2210
