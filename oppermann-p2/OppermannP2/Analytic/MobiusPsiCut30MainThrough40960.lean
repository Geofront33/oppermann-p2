import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough40448

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main40960 : PsiCarry := cutState% mainStep, 512, main40448

private theorem checked : walk mainStep 512 main40448 = main40960 := by
  decide +kernel

theorem mainCorrect40960 : MainCorrect point cap main40960 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect40448
  rwa [checked] at exactState

#print axioms mainCorrect40960

end OppermannP2.MobiusChebyshev.Anchor30.Cut
