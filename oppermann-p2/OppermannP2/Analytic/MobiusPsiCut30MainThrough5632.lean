import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough5120

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main5632 : PsiCarry := cutState% mainStep, 512, main5120

private theorem checked : walk mainStep 512 main5120 = main5632 := by
  decide +kernel

theorem mainCorrect5632 : MainCorrect point cap main5632 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect5120
  rwa [checked] at exactState

#print axioms mainCorrect5632

end OppermannP2.MobiusChebyshev.Anchor30.Cut
