import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough512

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main1024 : PsiCarry := cutState% mainStep, 512, main512

private theorem checked : walk mainStep 512 main512 = main1024 := by
  decide +kernel

theorem mainCorrect1024 : MainCorrect point cap main1024 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect512
  rwa [checked] at exactState

#print axioms mainCorrect1024

end OppermannP2.MobiusChebyshev.Anchor29.Cut
