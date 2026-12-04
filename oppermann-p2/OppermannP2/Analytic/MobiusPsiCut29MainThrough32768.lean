import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough32256

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main32768 : PsiCarry := cutState% mainStep, 512, main32256

private theorem checked : walk mainStep 512 main32256 = main32768 := by
  decide +kernel

theorem mainCorrect32768 : MainCorrect point cap main32768 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect32256
  rwa [checked] at exactState

#print axioms mainCorrect32768

end OppermannP2.MobiusChebyshev.Anchor29.Cut
