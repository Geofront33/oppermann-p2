import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough25088

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main25600 : PsiCarry := cutState% mainStep, 512, main25088

private theorem checked : walk mainStep 512 main25088 = main25600 := by
  decide +kernel

theorem mainCorrect25600 : MainCorrect point cap main25600 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect25088
  rwa [checked] at exactState

#print axioms mainCorrect25600

end OppermannP2.MobiusChebyshev.Anchor30.Cut
