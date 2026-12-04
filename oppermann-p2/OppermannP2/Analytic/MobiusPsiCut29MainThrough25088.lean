import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough24576

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main25088 : PsiCarry := cutState% mainStep, 512, main24576

private theorem checked : walk mainStep 512 main24576 = main25088 := by
  decide +kernel

theorem mainCorrect25088 : MainCorrect point cap main25088 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect24576
  rwa [checked] at exactState

#print axioms mainCorrect25088

end OppermannP2.MobiusChebyshev.Anchor29.Cut
