import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough10240

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main10752 : PsiCarry := cutState% mainStep, 512, main10240

private theorem checked : walk mainStep 512 main10240 = main10752 := by
  decide +kernel

theorem mainCorrect10752 : MainCorrect point cap main10752 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect10240
  rwa [checked] at exactState

#print axioms mainCorrect10752

end OppermannP2.MobiusChebyshev.Anchor30.Cut
