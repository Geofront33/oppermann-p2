import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough60416

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main60928 : PsiCarry := cutState% mainStep, 512, main60416

private theorem checked : walk mainStep 512 main60416 = main60928 := by
  decide +kernel

theorem mainCorrect60928 : MainCorrect point cap main60928 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect60416
  rwa [checked] at exactState

#print axioms mainCorrect60928

end OppermannP2.MobiusChebyshev.Anchor30.Cut
