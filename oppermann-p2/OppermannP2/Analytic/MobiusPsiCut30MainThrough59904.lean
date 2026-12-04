import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough59392

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main59904 : PsiCarry := cutState% mainStep, 512, main59392

private theorem checked : walk mainStep 512 main59392 = main59904 := by
  decide +kernel

theorem mainCorrect59904 : MainCorrect point cap main59904 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect59392
  rwa [checked] at exactState

#print axioms mainCorrect59904

end OppermannP2.MobiusChebyshev.Anchor30.Cut
