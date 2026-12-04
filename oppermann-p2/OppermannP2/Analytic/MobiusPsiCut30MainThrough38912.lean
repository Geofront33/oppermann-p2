import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough38400

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main38912 : PsiCarry := cutState% mainStep, 512, main38400

private theorem checked : walk mainStep 512 main38400 = main38912 := by
  decide +kernel

theorem mainCorrect38912 : MainCorrect point cap main38912 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect38400
  rwa [checked] at exactState

#print axioms mainCorrect38912

end OppermannP2.MobiusChebyshev.Anchor30.Cut
