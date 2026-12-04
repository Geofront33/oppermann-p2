import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough46080

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main46592 : PsiCarry := cutState% mainStep, 512, main46080

private theorem checked : walk mainStep 512 main46080 = main46592 := by
  decide +kernel

theorem mainCorrect46592 : MainCorrect point cap main46592 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect46080
  rwa [checked] at exactState

#print axioms mainCorrect46592

end OppermannP2.MobiusChebyshev.Anchor30.Cut
