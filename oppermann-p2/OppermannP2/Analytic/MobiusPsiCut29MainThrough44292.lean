import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough44032

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main44292 : PsiCarry := cutState% mainStep, 260, main44032

private theorem checked : walk mainStep 260 main44032 = main44292 := by
  decide +kernel

theorem mainCorrect44292 : MainCorrect point cap main44292 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 260 mainCorrect44032
  rwa [checked] at exactState

#print axioms mainCorrect44292

end OppermannP2.MobiusChebyshev.Anchor29.Cut
