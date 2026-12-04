import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough23040

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main23552 : PsiCarry := cutState% mainStep, 512, main23040

private theorem checked : walk mainStep 512 main23040 = main23552 := by
  decide +kernel

theorem mainCorrect23552 : MainCorrect point cap main23552 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect23040
  rwa [checked] at exactState

#print axioms mainCorrect23552

end OppermannP2.MobiusChebyshev.Anchor30.Cut
