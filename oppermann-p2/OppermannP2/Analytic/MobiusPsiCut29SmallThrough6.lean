import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough4

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def small6 : PsiCarry := cutState% smallStep, 2, small4

private theorem checked : walk smallStep 2 small4 = small6 := by
  decide +kernel

theorem smallCorrect6 : SmallCorrect point cap small6 := by
  have exactState := walk_correct (step:=smallStep) (P:=SmallCorrect point cap)
    (fun {s} h => @smallStable s h) 2 smallCorrect4
  rwa [checked] at exactState

#print axioms smallCorrect6

end OppermannP2.MobiusChebyshev.Anchor29.Cut
