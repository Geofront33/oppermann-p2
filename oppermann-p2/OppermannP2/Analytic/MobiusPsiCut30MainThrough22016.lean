import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough21504

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main22016 : PsiCarry := cutState% mainStep, 512, main21504

private theorem checked : walk mainStep 512 main21504 = main22016 := by
  decide +kernel

theorem mainCorrect22016 : MainCorrect point cap main22016 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect21504
  rwa [checked] at exactState

#print axioms mainCorrect22016

end OppermannP2.MobiusChebyshev.Anchor30.Cut
