import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough33792

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main34304 : PsiCarry := cutState% mainStep, 512, main33792

private theorem checked : walk mainStep 512 main33792 = main34304 := by
  decide +kernel

theorem mainCorrect34304 : MainCorrect point cap main34304 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect33792
  rwa [checked] at exactState

#print axioms mainCorrect34304

end OppermannP2.MobiusChebyshev.Anchor29.Cut
