import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough12288

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main12800 : PsiCarry := cutState% mainStep, 512, main12288

private theorem checked : walk mainStep 512 main12288 = main12800 := by
  decide +kernel

theorem mainCorrect12800 : MainCorrect point cap main12800 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect12288
  rwa [checked] at exactState

#print axioms mainCorrect12800

end OppermannP2.MobiusChebyshev.Anchor30.Cut
