import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough58368

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main58880 : PsiCarry := cutState% mainStep, 512, main58368

private theorem checked : walk mainStep 512 main58368 = main58880 := by
  decide +kernel

theorem mainCorrect58880 : MainCorrect point cap main58880 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect58368
  rwa [checked] at exactState

#print axioms mainCorrect58880

end OppermannP2.MobiusChebyshev.Anchor30.Cut
