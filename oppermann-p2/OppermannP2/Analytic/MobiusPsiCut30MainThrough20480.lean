import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough19968

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main20480 : PsiCarry := cutState% mainStep, 512, main19968

private theorem checked : walk mainStep 512 main19968 = main20480 := by
  decide +kernel

theorem mainCorrect20480 : MainCorrect point cap main20480 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect19968
  rwa [checked] at exactState

#print axioms mainCorrect20480

end OppermannP2.MobiusChebyshev.Anchor30.Cut
