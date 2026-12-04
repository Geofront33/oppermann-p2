import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough1536

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main2048 : PsiCarry := cutState% mainStep, 512, main1536

private theorem checked : walk mainStep 512 main1536 = main2048 := by
  decide +kernel

theorem mainCorrect2048 : MainCorrect point cap main2048 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect1536
  rwa [checked] at exactState

#print axioms mainCorrect2048

end OppermannP2.MobiusChebyshev.Anchor30.Cut
