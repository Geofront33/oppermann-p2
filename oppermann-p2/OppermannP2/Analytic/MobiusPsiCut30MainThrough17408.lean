import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough16896

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main17408 : PsiCarry := cutState% mainStep, 512, main16896

private theorem checked : walk mainStep 512 main16896 = main17408 := by
  decide +kernel

theorem mainCorrect17408 : MainCorrect point cap main17408 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect16896
  rwa [checked] at exactState

#print axioms mainCorrect17408

end OppermannP2.MobiusChebyshev.Anchor30.Cut
