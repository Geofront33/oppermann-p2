import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough35328

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main35840 : PsiCarry := cutState% mainStep, 512, main35328

private theorem checked : walk mainStep 512 main35328 = main35840 := by
  decide +kernel

theorem mainCorrect35840 : MainCorrect point cap main35840 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect35328
  rwa [checked] at exactState

#print axioms mainCorrect35840

end OppermannP2.MobiusChebyshev.Anchor29.Cut
