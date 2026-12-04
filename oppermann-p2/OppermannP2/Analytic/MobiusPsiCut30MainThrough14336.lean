import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough13824

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main14336 : PsiCarry := cutState% mainStep, 512, main13824

private theorem checked : walk mainStep 512 main13824 = main14336 := by
  decide +kernel

theorem mainCorrect14336 : MainCorrect point cap main14336 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect13824
  rwa [checked] at exactState

#print axioms mainCorrect14336

end OppermannP2.MobiusChebyshev.Anchor30.Cut
