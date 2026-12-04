import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough20992

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main21504 : PsiCarry := cutState% mainStep, 512, main20992

private theorem checked : walk mainStep 512 main20992 = main21504 := by
  decide +kernel

theorem mainCorrect21504 : MainCorrect point cap main21504 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect20992
  rwa [checked] at exactState

#print axioms mainCorrect21504

end OppermannP2.MobiusChebyshev.Anchor29.Cut
