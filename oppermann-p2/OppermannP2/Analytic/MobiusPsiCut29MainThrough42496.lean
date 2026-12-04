import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough41984

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main42496 : PsiCarry := cutState% mainStep, 512, main41984

private theorem checked : walk mainStep 512 main41984 = main42496 := by
  decide +kernel

theorem mainCorrect42496 : MainCorrect point cap main42496 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect41984
  rwa [checked] at exactState

#print axioms mainCorrect42496

end OppermannP2.MobiusChebyshev.Anchor29.Cut
