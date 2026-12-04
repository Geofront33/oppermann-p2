import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough24064

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main24576 : PsiCarry := cutState% mainStep, 512, main24064

private theorem checked : walk mainStep 512 main24064 = main24576 := by
  decide +kernel

theorem mainCorrect24576 : MainCorrect point cap main24576 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect24064
  rwa [checked] at exactState

#print axioms mainCorrect24576

end OppermannP2.MobiusChebyshev.Anchor29.Cut
