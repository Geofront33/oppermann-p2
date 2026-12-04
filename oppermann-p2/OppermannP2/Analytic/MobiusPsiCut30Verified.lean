import OppermannP2.Analytic.MobiusPsiCut30MainThrough61440
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough4095

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


theorem psi_close : |Chebyshev.psi ((2:ℝ)^30)-(2:ℝ)^30| ≤ 30000 := by
  have result := cut_absolute_error (error:=30000) mainCorrect61440 (by decide)
    smallCorrect4095 (by decide) (by decide) (by decide)
  simpa only [point,Nat.cast_pow,Nat.cast_ofNat] using result

#print axioms psi_close

end OppermannP2.MobiusChebyshev.Anchor30.Cut
