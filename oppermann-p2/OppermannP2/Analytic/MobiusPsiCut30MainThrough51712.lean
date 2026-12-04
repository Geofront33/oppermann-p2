import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough51200

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main51712 : PsiCarry := cutState% mainStep, 512, main51200

private theorem checked : walk mainStep 512 main51200 = main51712 := by
  decide +kernel

theorem mainCorrect51712 : MainCorrect point cap main51712 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect51200
  rwa [checked] at exactState

#print axioms mainCorrect51712

end OppermannP2.MobiusChebyshev.Anchor30.Cut
