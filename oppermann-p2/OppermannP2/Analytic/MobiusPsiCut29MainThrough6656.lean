import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusPsiCut29MainThrough6144

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main6656 : PsiCarry := cutState% mainStep, 512, main6144

private theorem checked : walk mainStep 512 main6144 = main6656 := by
  decide +kernel

theorem mainCorrect6656 : MainCorrect point cap main6656 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect6144
  rwa [checked] at exactState

#print axioms mainCorrect6656

end OppermannP2.MobiusChebyshev.Anchor29.Cut
