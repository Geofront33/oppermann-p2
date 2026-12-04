import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough54784

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main55296 : PsiCarry := cutState% mainStep, 512, main54784

private theorem checked : walk mainStep 512 main54784 = main55296 := by
  decide +kernel

theorem mainCorrect55296 : MainCorrect point cap main55296 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect54784
  rwa [checked] at exactState

#print axioms mainCorrect55296

end OppermannP2.MobiusChebyshev.Anchor30.Cut
