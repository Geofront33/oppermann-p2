import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough10752

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main11264 : PsiCarry := cutState% mainStep, 512, main10752

private theorem checked : walk mainStep 512 main10752 = main11264 := by
  decide +kernel

theorem mainCorrect11264 : MainCorrect point cap main11264 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect10752
  rwa [checked] at exactState

#print axioms mainCorrect11264

end OppermannP2.MobiusChebyshev.Anchor29.Cut
