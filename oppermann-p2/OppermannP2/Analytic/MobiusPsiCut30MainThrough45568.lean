import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough45056

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main45568 : PsiCarry := cutState% mainStep, 512, main45056

private theorem checked : walk mainStep 512 main45056 = main45568 := by
  decide +kernel

theorem mainCorrect45568 : MainCorrect point cap main45568 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect45056
  rwa [checked] at exactState

#print axioms mainCorrect45568

end OppermannP2.MobiusChebyshev.Anchor30.Cut
