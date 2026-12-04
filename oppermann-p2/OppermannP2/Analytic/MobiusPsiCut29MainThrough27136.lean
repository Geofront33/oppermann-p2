import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough26624

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main27136 : PsiCarry := cutState% mainStep, 512, main26624

private theorem checked : walk mainStep 512 main26624 = main27136 := by
  decide +kernel

theorem mainCorrect27136 : MainCorrect point cap main27136 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect26624
  rwa [checked] at exactState

#print axioms mainCorrect27136

end OppermannP2.MobiusChebyshev.Anchor29.Cut
