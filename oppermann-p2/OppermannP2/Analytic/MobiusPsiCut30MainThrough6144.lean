import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough5632

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main6144 : PsiCarry := cutState% mainStep, 512, main5632

private theorem checked : walk mainStep 512 main5632 = main6144 := by
  decide +kernel

theorem mainCorrect6144 : MainCorrect point cap main6144 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect5632
  rwa [checked] at exactState

#print axioms mainCorrect6144

end OppermannP2.MobiusChebyshev.Anchor30.Cut
