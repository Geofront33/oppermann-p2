import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough4096

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main4608 : PsiCarry := cutState% mainStep, 512, main4096

private theorem checked : walk mainStep 512 main4096 = main4608 := by
  decide +kernel

theorem mainCorrect4608 : MainCorrect point cap main4608 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect4096
  rwa [checked] at exactState

#print axioms mainCorrect4608

end OppermannP2.MobiusChebyshev.Anchor29.Cut
