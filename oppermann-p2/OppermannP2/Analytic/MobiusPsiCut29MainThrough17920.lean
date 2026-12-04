import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough17408

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main17920 : PsiCarry := cutState% mainStep, 512, main17408

private theorem checked : walk mainStep 512 main17408 = main17920 := by
  decide +kernel

theorem mainCorrect17920 : MainCorrect point cap main17920 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect17408
  rwa [checked] at exactState

#print axioms mainCorrect17920

end OppermannP2.MobiusChebyshev.Anchor29.Cut
