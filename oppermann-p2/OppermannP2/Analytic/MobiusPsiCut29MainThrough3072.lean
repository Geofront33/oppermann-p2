import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough2560

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main3072 : PsiCarry := cutState% mainStep, 512, main2560

private theorem checked : walk mainStep 512 main2560 = main3072 := by
  decide +kernel

theorem mainCorrect3072 : MainCorrect point cap main3072 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect2560
  rwa [checked] at exactState

#print axioms mainCorrect3072

end OppermannP2.MobiusChebyshev.Anchor29.Cut
