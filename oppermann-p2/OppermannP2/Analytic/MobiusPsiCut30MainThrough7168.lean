import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough6656

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main7168 : PsiCarry := cutState% mainStep, 512, main6656

private theorem checked : walk mainStep 512 main6656 = main7168 := by
  decide +kernel

theorem mainCorrect7168 : MainCorrect point cap main7168 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect6656
  rwa [checked] at exactState

#print axioms mainCorrect7168

end OppermannP2.MobiusChebyshev.Anchor30.Cut
