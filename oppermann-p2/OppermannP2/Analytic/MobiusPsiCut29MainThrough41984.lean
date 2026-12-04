import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough41472

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main41984 : PsiCarry := cutState% mainStep, 512, main41472

private theorem checked : walk mainStep 512 main41472 = main41984 := by
  decide +kernel

theorem mainCorrect41984 : MainCorrect point cap main41984 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect41472
  rwa [checked] at exactState

#print axioms mainCorrect41984

end OppermannP2.MobiusChebyshev.Anchor29.Cut
