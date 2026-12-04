import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough50688

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main51200 : PsiCarry := cutState% mainStep, 512, main50688

private theorem checked : walk mainStep 512 main50688 = main51200 := by
  decide +kernel

theorem mainCorrect51200 : MainCorrect point cap main51200 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect50688
  rwa [checked] at exactState

#print axioms mainCorrect51200

end OppermannP2.MobiusChebyshev.Anchor30.Cut
