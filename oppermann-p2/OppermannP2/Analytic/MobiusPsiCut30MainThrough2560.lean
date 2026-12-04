import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough2048

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main2560 : PsiCarry := cutState% mainStep, 512, main2048

private theorem checked : walk mainStep 512 main2048 = main2560 := by
  decide +kernel

theorem mainCorrect2560 : MainCorrect point cap main2560 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect2048
  rwa [checked] at exactState

#print axioms mainCorrect2560

end OppermannP2.MobiusChebyshev.Anchor30.Cut
