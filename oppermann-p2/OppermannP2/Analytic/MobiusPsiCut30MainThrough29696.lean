import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough29184

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main29696 : PsiCarry := cutState% mainStep, 512, main29184

private theorem checked : walk mainStep 512 main29184 = main29696 := by
  decide +kernel

theorem mainCorrect29696 : MainCorrect point cap main29696 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect29184
  rwa [checked] at exactState

#print axioms mainCorrect29696

end OppermannP2.MobiusChebyshev.Anchor30.Cut
