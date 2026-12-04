import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough55296

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main55808 : PsiCarry := cutState% mainStep, 512, main55296

private theorem checked : walk mainStep 512 main55296 = main55808 := by
  decide +kernel

theorem mainCorrect55808 : MainCorrect point cap main55808 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect55296
  rwa [checked] at exactState

#print axioms mainCorrect55808

end OppermannP2.MobiusChebyshev.Anchor30.Cut
