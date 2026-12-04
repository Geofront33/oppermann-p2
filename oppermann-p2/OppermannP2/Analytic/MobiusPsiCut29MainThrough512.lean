import OppermannP2.Analytic.MobiusPsiCut29Bank

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main512 : PsiCarry := cutState% mainStep, 512, main0

private theorem checked : walk mainStep 512 main0 = main512 := by
  decide +kernel

theorem mainCorrect512 : MainCorrect point cap main512 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect0
  rwa [checked] at exactState

#print axioms mainCorrect512

end OppermannP2.MobiusChebyshev.Anchor29.Cut
