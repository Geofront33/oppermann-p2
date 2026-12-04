import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough23552

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main24064 : PsiCarry := cutState% mainStep, 512, main23552

private theorem checked : walk mainStep 512 main23552 = main24064 := by
  decide +kernel

theorem mainCorrect24064 : MainCorrect point cap main24064 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect23552
  rwa [checked] at exactState

#print axioms mainCorrect24064

end OppermannP2.MobiusChebyshev.Anchor30.Cut
