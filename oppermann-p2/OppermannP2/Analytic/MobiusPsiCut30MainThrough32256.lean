import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough31744

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main32256 : PsiCarry := cutState% mainStep, 512, main31744

private theorem checked : walk mainStep 512 main31744 = main32256 := by
  decide +kernel

theorem mainCorrect32256 : MainCorrect point cap main32256 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect31744
  rwa [checked] at exactState

#print axioms mainCorrect32256

end OppermannP2.MobiusChebyshev.Anchor30.Cut
