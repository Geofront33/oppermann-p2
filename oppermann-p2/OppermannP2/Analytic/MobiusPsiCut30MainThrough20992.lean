import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough20480

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main20992 : PsiCarry := cutState% mainStep, 512, main20480

private theorem checked : walk mainStep 512 main20480 = main20992 := by
  decide +kernel

theorem mainCorrect20992 : MainCorrect point cap main20992 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect20480
  rwa [checked] at exactState

#print axioms mainCorrect20992

end OppermannP2.MobiusChebyshev.Anchor30.Cut
