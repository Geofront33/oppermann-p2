import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough53760

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main54272 : PsiCarry := cutState% mainStep, 512, main53760

private theorem checked : walk mainStep 512 main53760 = main54272 := by
  decide +kernel

theorem mainCorrect54272 : MainCorrect point cap main54272 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect53760
  rwa [checked] at exactState

#print axioms mainCorrect54272

end OppermannP2.MobiusChebyshev.Anchor30.Cut
