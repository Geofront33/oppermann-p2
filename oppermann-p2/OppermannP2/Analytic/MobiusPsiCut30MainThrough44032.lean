import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough43520

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main44032 : PsiCarry := cutState% mainStep, 512, main43520

private theorem checked : walk mainStep 512 main43520 = main44032 := by
  decide +kernel

theorem mainCorrect44032 : MainCorrect point cap main44032 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect43520
  rwa [checked] at exactState

#print axioms mainCorrect44032

end OppermannP2.MobiusChebyshev.Anchor30.Cut
