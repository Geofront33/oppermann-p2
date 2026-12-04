import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough14336

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main14848 : PsiCarry := cutState% mainStep, 512, main14336

private theorem checked : walk mainStep 512 main14336 = main14848 := by
  decide +kernel

theorem mainCorrect14848 : MainCorrect point cap main14848 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect14336
  rwa [checked] at exactState

#print axioms mainCorrect14848

end OppermannP2.MobiusChebyshev.Anchor30.Cut
