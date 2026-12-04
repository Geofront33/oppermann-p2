import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough39936

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main40448 : PsiCarry := cutState% mainStep, 512, main39936

private theorem checked : walk mainStep 512 main39936 = main40448 := by
  decide +kernel

theorem mainCorrect40448 : MainCorrect point cap main40448 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect39936
  rwa [checked] at exactState

#print axioms mainCorrect40448

end OppermannP2.MobiusChebyshev.Anchor29.Cut
