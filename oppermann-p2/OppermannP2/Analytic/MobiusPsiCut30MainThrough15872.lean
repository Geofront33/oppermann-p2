import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough15360

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main15872 : PsiCarry := cutState% mainStep, 512, main15360

private theorem checked : walk mainStep 512 main15360 = main15872 := by
  decide +kernel

theorem mainCorrect15872 : MainCorrect point cap main15872 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect15360
  rwa [checked] at exactState

#print axioms mainCorrect15872

end OppermannP2.MobiusChebyshev.Anchor30.Cut
