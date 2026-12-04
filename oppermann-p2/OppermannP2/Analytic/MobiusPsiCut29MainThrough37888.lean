import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough37376

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main37888 : PsiCarry := cutState% mainStep, 512, main37376

private theorem checked : walk mainStep 512 main37376 = main37888 := by
  decide +kernel

theorem mainCorrect37888 : MainCorrect point cap main37888 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect37376
  rwa [checked] at exactState

#print axioms mainCorrect37888

end OppermannP2.MobiusChebyshev.Anchor29.Cut
