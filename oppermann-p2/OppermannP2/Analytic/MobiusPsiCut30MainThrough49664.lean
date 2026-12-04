import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough49152

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main49664 : PsiCarry := cutState% mainStep, 512, main49152

private theorem checked : walk mainStep 512 main49152 = main49664 := by
  decide +kernel

theorem mainCorrect49664 : MainCorrect point cap main49664 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect49152
  rwa [checked] at exactState

#print axioms mainCorrect49664

end OppermannP2.MobiusChebyshev.Anchor30.Cut
