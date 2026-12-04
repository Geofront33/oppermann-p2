import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough3

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def small4 : PsiCarry := cutState% smallStep, 1, small3

private theorem checked : walk smallStep 1 small3 = small4 := by
  decide +kernel

theorem smallCorrect4 : SmallCorrect point cap small4 := by
  have exactState := walk_correct (step:=smallStep) (P:=SmallCorrect point cap)
    (fun {s} h => @smallStable s h) 1 smallCorrect3
  rwa [checked] at exactState

#print axioms smallCorrect4

end OppermannP2.MobiusChebyshev.Anchor29.Cut
