import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough37888

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main38400 : PsiCarry := cutState% mainStep, 512, main37888

private theorem checked : walk mainStep 512 main37888 = main38400 := by
  decide +kernel

theorem mainCorrect38400 : MainCorrect point cap main38400 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect37888
  rwa [checked] at exactState

#print axioms mainCorrect38400

end OppermannP2.MobiusChebyshev.Anchor30.Cut
