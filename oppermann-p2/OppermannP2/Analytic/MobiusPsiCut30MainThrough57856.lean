import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough57344

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main57856 : PsiCarry := cutState% mainStep, 512, main57344

private theorem checked : walk mainStep 512 main57344 = main57856 := by
  decide +kernel

theorem mainCorrect57856 : MainCorrect point cap main57856 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect57344
  rwa [checked] at exactState

#print axioms mainCorrect57856

end OppermannP2.MobiusChebyshev.Anchor30.Cut
