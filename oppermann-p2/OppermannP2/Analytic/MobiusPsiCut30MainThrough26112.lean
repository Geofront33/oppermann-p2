import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough25600

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main26112 : PsiCarry := cutState% mainStep, 512, main25600

private theorem checked : walk mainStep 512 main25600 = main26112 := by
  decide +kernel

theorem mainCorrect26112 : MainCorrect point cap main26112 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect25600
  rwa [checked] at exactState

#print axioms mainCorrect26112

end OppermannP2.MobiusChebyshev.Anchor30.Cut
