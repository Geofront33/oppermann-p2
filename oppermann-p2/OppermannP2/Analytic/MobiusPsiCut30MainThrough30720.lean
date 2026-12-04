import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough30208

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main30720 : PsiCarry := cutState% mainStep, 512, main30208

private theorem checked : walk mainStep 512 main30208 = main30720 := by
  decide +kernel

theorem mainCorrect30720 : MainCorrect point cap main30720 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect30208
  rwa [checked] at exactState

#print axioms mainCorrect30720

end OppermannP2.MobiusChebyshev.Anchor30.Cut
