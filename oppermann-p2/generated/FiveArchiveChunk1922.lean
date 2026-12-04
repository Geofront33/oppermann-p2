import FiveObservedChunk1922
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk1922

private theorem accepted1874 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1922.limits 1874 8 = true :=
  fiveReceiptTrue%

private theorem accepted1882 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1922.limits 1882 8 = true :=
  fiveReceiptTrue%

private theorem accepted1890 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1922.limits 1890 8 = true :=
  fiveReceiptTrue%

private theorem accepted1898 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1922.limits 1898 8 = true :=
  fiveReceiptTrue%

private theorem accepted1906 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1922.limits 1906 8 = true :=
  fiveReceiptTrue%

private theorem accepted1914 :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1922.limits 1914 8 = true :=
  fiveReceiptTrue%

attribute [local irreducible] CeilingBank.checkDenseRange

theorem checked :
    LimitArchive.bank.checkDenseRange FiveObservedChunk1922.limits 1874 48 = true :=
  (CeilingBank.checkDenseRange_append (first := 1874) (mid := 1898) (left := 24) (right := 24) (length := 48) rfl rfl (CeilingBank.checkDenseRange_append (first := 1874) (mid := 1882) (left := 8) (right := 16) (length := 24) rfl rfl accepted1874 (CeilingBank.checkDenseRange_append (first := 1882) (mid := 1890) (left := 8) (right := 8) (length := 16) rfl rfl accepted1882 accepted1890)) (CeilingBank.checkDenseRange_append (first := 1898) (mid := 1906) (left := 8) (right := 16) (length := 24) rfl rfl accepted1898 (CeilingBank.checkDenseRange_append (first := 1906) (mid := 1914) (left := 8) (right := 8) (length := 16) rfl rfl accepted1906 accepted1914)))

theorem segment : ObservedSegment LimitArchive.limits 1874 1922 FivePackedReplay.Through1876.initial FivePackedReplay.Through1922.ending :=
  FiveObservedChunk1922.segment.useCeilingBank (length := 48) rfl checked

end FiveArchiveChunk1922
