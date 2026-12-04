import FiveObservedChunk2162
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk2162

private theorem accepted2114 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2162.limits 2114 8 = true :=
  fiveReceiptTrue%

private theorem accepted2122 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2162.limits 2122 8 = true :=
  fiveReceiptTrue%

private theorem accepted2130 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2162.limits 2130 8 = true :=
  fiveReceiptTrue%

private theorem accepted2138 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2162.limits 2138 8 = true :=
  fiveReceiptTrue%

private theorem accepted2146 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2162.limits 2146 8 = true :=
  fiveReceiptTrue%

private theorem accepted2154 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2162.limits 2154 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk2162.limits 2114 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 2114) (mid := 2138) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 2114) (mid := 2122) (left := 8) (right := 16) (length := 24) rfl rfl accepted2114 (CeilingBank.checkDenseRange_append (first := 2122) (mid := 2130) (left := 8) (right := 8) (length := 16) rfl rfl accepted2122 accepted2130)) (CeilingBank.checkDenseRange_append (first := 2138) (mid := 2146) (left := 8) (right := 16) (length := 24) rfl rfl accepted2138 (CeilingBank.checkDenseRange_append (first := 2146) (mid := 2154) (left := 8) (right := 8) (length := 16) rfl rfl accepted2146 accepted2154)))

theorem segment : ObservedSegment LimitArchive.limits 2114 2162 FivePackedReplay.Through2116.initial FivePackedReplay.Through2162.ending :=
  FiveObservedChunk2162.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk2162
