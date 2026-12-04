import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough18432

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main18944 : PsiCarry := cutState% mainStep, 512, main18432

private theorem checked : walk mainStep 512 main18432 = main18944 := by
  decide +kernel

theorem mainCorrect18944 : MainCorrect point cap main18944 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect18432
  rwa [checked] at exactState

#print axioms mainCorrect18944

end OppermannP2.MobiusChebyshev.Anchor29.Cut
