import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough13312

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main13824 : PsiCarry := cutState% mainStep, 512, main13312

private theorem checked : walk mainStep 512 main13312 = main13824 := by
  decide +kernel

theorem mainCorrect13824 : MainCorrect point cap main13824 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect13312
  rwa [checked] at exactState

#print axioms mainCorrect13824

end OppermannP2.MobiusChebyshev.Anchor29.Cut
