import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough33280

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main33792 : PsiCarry := cutState% mainStep, 512, main33280

private theorem checked : walk mainStep 512 main33280 = main33792 := by
  decide +kernel

theorem mainCorrect33792 : MainCorrect point cap main33792 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect33280
  rwa [checked] at exactState

#print axioms mainCorrect33792

end OppermannP2.MobiusChebyshev.Anchor30.Cut
