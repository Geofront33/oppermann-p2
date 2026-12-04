import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough26112

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main26624 : PsiCarry := cutState% mainStep, 512, main26112

private theorem checked : walk mainStep 512 main26112 = main26624 := by
  decide +kernel

theorem mainCorrect26624 : MainCorrect point cap main26624 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect26112
  rwa [checked] at exactState

#print axioms mainCorrect26624

end OppermannP2.MobiusChebyshev.Anchor29.Cut
