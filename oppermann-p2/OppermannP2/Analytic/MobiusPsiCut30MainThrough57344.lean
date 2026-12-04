import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusPsiCut30MainThrough56832

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def main57344 : PsiCarry := cutState% mainStep, 512, main56832

private theorem checked : walk mainStep 512 main56832 = main57344 := by
  decide +kernel

theorem mainCorrect57344 : MainCorrect point cap main57344 := by
  have exactState := walk_correct (step:=mainStep) (P:=MainCorrect point cap)
    (fun {s} h => @mainStable s h) 512 mainCorrect56832
  rwa [checked] at exactState

#print axioms mainCorrect57344

end OppermannP2.MobiusChebyshev.Anchor30.Cut
