import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough44032

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main44544 : PsiCarry := cutState% mainStep, 512, main44032

private theorem checked : walk mainStep 512 main44032 = main44544 := by
  decide +kernel

theorem mainCorrect44544 : MainCorrect point cap main44544 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect44032
  rwa [checked] at exactState

#print axioms mainCorrect44544

end OppermannP2.MobiusChebyshev.Anchor30.Cut
