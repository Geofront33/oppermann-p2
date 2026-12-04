import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough18944

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main19456 : PsiCarry := cutState% mainStep, 512, main18944

private theorem checked : walk mainStep 512 main18944 = main19456 := by
  decide +kernel

theorem mainCorrect19456 : MainCorrect point cap main19456 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect18944
  rwa [checked] at exactState

#print axioms mainCorrect19456

end OppermannP2.MobiusChebyshev.Anchor29.Cut
