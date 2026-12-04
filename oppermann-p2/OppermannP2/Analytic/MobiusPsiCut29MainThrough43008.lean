import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough42496

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main43008 : PsiCarry := cutState% mainStep, 512, main42496

private theorem checked : walk mainStep 512 main42496 = main43008 := by
  decide +kernel

theorem mainCorrect43008 : MainCorrect point cap main43008 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect42496
  rwa [checked] at exactState

#print axioms mainCorrect43008

end OppermannP2.MobiusChebyshev.Anchor29.Cut
