import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough31232

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main31744 : PsiCarry := cutState% mainStep, 512, main31232

private theorem checked : walk mainStep 512 main31232 = main31744 := by
  decide +kernel

theorem mainCorrect31744 : MainCorrect point cap main31744 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect31232
  rwa [checked] at exactState

#print axioms mainCorrect31744

end OppermannP2.MobiusChebyshev.Anchor29.Cut
