import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough44544

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main45056 : PsiCarry := cutState% mainStep, 512, main44544

private theorem checked : walk mainStep 512 main44544 = main45056 := by
  decide +kernel

theorem mainCorrect45056 : MainCorrect point cap main45056 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect44544
  rwa [checked] at exactState

#print axioms mainCorrect45056

end OppermannP2.MobiusChebyshev.Anchor30.Cut
