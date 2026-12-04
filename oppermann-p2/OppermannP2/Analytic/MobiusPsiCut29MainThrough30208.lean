import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough29696

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main30208 : PsiCarry := cutState% mainStep, 512, main29696

private theorem checked : walk mainStep 512 main29696 = main30208 := by
  decide +kernel

theorem mainCorrect30208 : MainCorrect point cap main30208 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect29696
  rwa [checked] at exactState

#print axioms mainCorrect30208

end OppermannP2.MobiusChebyshev.Anchor29.Cut
