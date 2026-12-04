import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough34816

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main35328 : PsiCarry := cutState% mainStep, 512, main34816

private theorem checked : walk mainStep 512 main34816 = main35328 := by
  decide +kernel

theorem mainCorrect35328 : MainCorrect point cap main35328 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect34816
  rwa [checked] at exactState

#print axioms mainCorrect35328

end OppermannP2.MobiusChebyshev.Anchor29.Cut
