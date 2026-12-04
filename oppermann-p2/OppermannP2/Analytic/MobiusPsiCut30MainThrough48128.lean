import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough47616

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main48128 : PsiCarry := cutState% mainStep, 512, main47616

private theorem checked : walk mainStep 512 main47616 = main48128 := by
  decide +kernel

theorem mainCorrect48128 : MainCorrect point cap main48128 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect47616
  rwa [checked] at exactState

#print axioms mainCorrect48128

end OppermannP2.MobiusChebyshev.Anchor30.Cut
