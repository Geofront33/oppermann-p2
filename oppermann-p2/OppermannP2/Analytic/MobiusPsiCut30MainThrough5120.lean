import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough4608

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main5120 : PsiCarry := cutState% mainStep, 512, main4608

private theorem checked : walk mainStep 512 main4608 = main5120 := by
  decide +kernel

theorem mainCorrect5120 : MainCorrect point cap main5120 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect4608
  rwa [checked] at exactState

#print axioms mainCorrect5120

end OppermannP2.MobiusChebyshev.Anchor30.Cut
