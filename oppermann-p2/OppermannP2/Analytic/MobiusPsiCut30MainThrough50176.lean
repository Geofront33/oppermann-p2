import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough49664

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main50176 : PsiCarry := cutState% mainStep, 512, main49664

private theorem checked : walk mainStep 512 main49664 = main50176 := by
  decide +kernel

theorem mainCorrect50176 : MainCorrect point cap main50176 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect49664
  rwa [checked] at exactState

#print axioms mainCorrect50176

end OppermannP2.MobiusChebyshev.Anchor30.Cut
