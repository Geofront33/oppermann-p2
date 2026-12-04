import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough27136

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main27648 : PsiCarry := cutState% mainStep, 512, main27136

private theorem checked : walk mainStep 512 main27136 = main27648 := by
  decide +kernel

theorem mainCorrect27648 : MainCorrect point cap main27648 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect27136
  rwa [checked] at exactState

#print axioms mainCorrect27648

end OppermannP2.MobiusChebyshev.Anchor30.Cut
