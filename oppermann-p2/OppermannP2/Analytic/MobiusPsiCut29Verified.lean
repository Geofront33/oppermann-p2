import OppermannP2.Analytic.MobiusPsiCut29MainThrough44292
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough2047

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


theorem psi_close : |Chebyshev.psi ((2:ℝ)^29)-(2:ℝ)^29| ≤ 16000 := by
  have result := cut_absolute_error (error:=16000) mainCorrect44292 (by decide)
    smallCorrect2047 (by decide) (by decide) (by decide)
  simpa only [point,Nat.cast_pow,Nat.cast_ofNat] using result

#print axioms psi_close

end OppermannP2.MobiusChebyshev.Anchor29.Cut
