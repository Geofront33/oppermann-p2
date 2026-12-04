import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough6
import OppermannP2.Analytic.MobiusPsiCut29Excluded7

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def small7 : PsiCarry := cutState% smallStep, 1, small6

private theorem checked : walk smallStep 1 small6 = small7 := by
  change cutSmall point cap Base18.values small6 = small7
  refine (cutSmall_of_excluded (k:=7) (by decide) (by decide) (by decide +kernel) excluded7).trans ?_
  decide +kernel

theorem smallCorrect7 : SmallCorrect point cap small7 := by
  have exactState := walk_correct (step:=smallStep) (P:=SmallCorrect point cap)
    (fun {s} h => @smallStable s h) 1 smallCorrect6
  rwa [checked] at exactState

#print axioms smallCorrect7

end OppermannP2.MobiusChebyshev.Anchor29.Cut
