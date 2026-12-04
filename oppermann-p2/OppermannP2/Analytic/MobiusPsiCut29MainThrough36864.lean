import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough36352

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main36864 : PsiCarry := cutState% mainStep, 512, main36352

private theorem checked : walk mainStep 512 main36352 = main36864 := by
  decide +kernel

theorem mainCorrect36864 : MainCorrect point cap main36864 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect36352
  rwa [checked] at exactState

#print axioms mainCorrect36864

end OppermannP2.MobiusChebyshev.Anchor29.Cut
