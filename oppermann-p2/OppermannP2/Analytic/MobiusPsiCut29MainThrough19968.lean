import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough19456

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main19968 : PsiCarry := cutState% mainStep, 512, main19456

private theorem checked : walk mainStep 512 main19456 = main19968 := by
  decide +kernel

theorem mainCorrect19968 : MainCorrect point cap main19968 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect19456
  rwa [checked] at exactState

#print axioms mainCorrect19968

end OppermannP2.MobiusChebyshev.Anchor29.Cut
