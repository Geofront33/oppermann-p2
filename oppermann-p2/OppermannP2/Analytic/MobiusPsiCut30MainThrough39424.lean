import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough38912

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main39424 : PsiCarry := cutState% mainStep, 512, main38912

private theorem checked : walk mainStep 512 main38912 = main39424 := by
  decide +kernel

theorem mainCorrect39424 : MainCorrect point cap main39424 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect38912
  rwa [checked] at exactState

#print axioms mainCorrect39424

end OppermannP2.MobiusChebyshev.Anchor30.Cut
