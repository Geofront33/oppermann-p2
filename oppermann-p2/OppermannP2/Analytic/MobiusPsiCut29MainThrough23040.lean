import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough22528

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main23040 : PsiCarry := cutState% mainStep, 512, main22528

private theorem checked : walk mainStep 512 main22528 = main23040 := by
  decide +kernel

theorem mainCorrect23040 : MainCorrect point cap main23040 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect22528
  rwa [checked] at exactState

#print axioms mainCorrect23040

end OppermannP2.MobiusChebyshev.Anchor29.Cut
