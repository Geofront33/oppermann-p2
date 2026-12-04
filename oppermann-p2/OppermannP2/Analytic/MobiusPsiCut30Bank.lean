import OppermannP2.Analytic.MobiusMertensThrough262144
import OppermannP2.Analytic.MobiusCutProposal

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


def point : ℕ := 2^30
abbrev cap : ℕ := 262144
def mainStep := cutMain point cap Base18.values
def smallStep := cutSmall point cap Base18.values
def main0 : PsiCarry := ⟨cutAt point cap+1,0,0⟩
def small0 : PsiCarry := PsiCarry.start

theorem mainCorrect0 : MainCorrect point cap main0 := cutMain_start
theorem smallCorrect0 : SmallCorrect point cap small0 := cutSmall_start

theorem mainStable {s : PsiCarry} (start : MainCorrect point cap s) :
    MainCorrect point cap (mainStep s) :=
  cutMain_step (by decide) (by decide) (fun _ fit => Base18.mertens_through262144 fit) start

theorem smallStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (smallStep s) :=
  cutSmall_step (by decide) (fun _ fit => Base18.mertens_through262144 fit) start

#print axioms mainStable

end OppermannP2.MobiusChebyshev.Anchor30.Cut
