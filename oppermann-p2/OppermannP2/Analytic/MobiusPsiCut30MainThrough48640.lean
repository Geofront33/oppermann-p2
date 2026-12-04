import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough48128

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main48640 : PsiCarry := cutState% mainStep, 512, main48128

private theorem checked : walk mainStep 512 main48128 = main48640 := by
  decide +kernel

theorem mainCorrect48640 : MainCorrect point cap main48640 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect48128
  rwa [checked] at exactState

#print axioms mainCorrect48640

end OppermannP2.MobiusChebyshev.Anchor30.Cut
