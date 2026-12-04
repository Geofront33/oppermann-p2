import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough58880

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main59392 : PsiCarry := cutState% mainStep, 512, main58880

private theorem checked : walk mainStep 512 main58880 = main59392 := by
  decide +kernel

theorem mainCorrect59392 : MainCorrect point cap main59392 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect58880
  rwa [checked] at exactState

#print axioms mainCorrect59392

end OppermannP2.MobiusChebyshev.Anchor30.Cut
