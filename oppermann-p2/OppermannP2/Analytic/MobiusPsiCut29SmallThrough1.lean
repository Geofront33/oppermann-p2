import OppermannP2.Analytic.MobiusPsiCut29Bank

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def small1 : PsiCarry := cutState% smallStep, 1, small0

private theorem checked : walk smallStep 1 small0 = small1 := by
  decide +kernel

theorem smallCorrect1 : SmallCorrect point cap small1 := by
  have exactState := walk_correct (step:=smallStep) (P:=SmallCorrect point cap)
    (fun {s} h => @smallStable s h) 1 smallCorrect0
  rwa [checked] at exactState

#print axioms smallCorrect1

end OppermannP2.MobiusChebyshev.Anchor29.Cut
