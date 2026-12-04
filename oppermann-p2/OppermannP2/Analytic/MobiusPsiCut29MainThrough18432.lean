import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough17920

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main18432 : PsiCarry := cutState% mainStep, 512, main17920

private theorem checked : walk mainStep 512 main17920 = main18432 := by
  decide +kernel

theorem mainCorrect18432 : MainCorrect point cap main18432 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect17920
  rwa [checked] at exactState

#print axioms mainCorrect18432

end OppermannP2.MobiusChebyshev.Anchor29.Cut
