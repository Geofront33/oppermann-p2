import FiveObservedChunk2066
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2066

private theorem accepted2018 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2066.limits 2018 8 = true :=
  fiveReceiptTrue%

private theorem accepted2026 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2066.limits 2026 8 = true :=
  fiveReceiptTrue%

private theorem accepted2034 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2066.limits 2034 8 = true :=
  fiveReceiptTrue%

private theorem accepted2042 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2066.limits 2042 8 = true :=
  fiveReceiptTrue%

private theorem accepted2050 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2066.limits 2050 8 = true :=
  fiveReceiptTrue%

private theorem accepted2058 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2066.limits 2058 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2066.limits 2018 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 2018) (mid := 2042) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 2018) (mid := 2026) (left := 8) (right := 16) (length := 24) rfl rfl accepted2018 (CeilingBank.checkDenseRange_append (first := 2026) (mid := 2034) (left := 8) (right := 8) (length := 16) rfl rfl accepted2026 accepted2034)) (CeilingBank.checkDenseRange_append (first := 2042) (mid := 2050) (left := 8) (right := 16) (length := 24) rfl rfl accepted2042 (CeilingBank.checkDenseRange_append (first := 2050) (mid := 2058) (left := 8) (right := 8) (length := 16) rfl rfl accepted2050 accepted2058)))

theorem segment : ObservedSegment LimitArchive.limits 2018 2066 FivePackedReplay.Through2020.initial FivePackedReplay.Through2066.ending :=
  FiveObservedChunk2066.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk2066
