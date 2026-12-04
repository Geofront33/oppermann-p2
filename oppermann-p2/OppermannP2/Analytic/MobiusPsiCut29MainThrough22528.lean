import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough22016

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main22528 : PsiCarry := cutState% mainStep, 512, main22016

private theorem checked : walk mainStep 512 main22016 = main22528 := by
  decide +kernel

theorem mainCorrect22528 : MainCorrect point cap main22528 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect22016
  rwa [checked] at exactState

#print axioms mainCorrect22528

end OppermannP2.MobiusChebyshev.Anchor29.Cut
