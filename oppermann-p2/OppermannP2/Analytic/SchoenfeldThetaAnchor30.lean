import OppermannP2.Analytic.MobiusPsiCut30Verified
import OppermannP2.Analytic.SchoenfeldThetaAnchor29

/-! The second exact dyadic checkpoint for the refined joint sieve. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev

theorem theta_anchor30 : ThetaAnchor ((2 : ℝ)^30) := by
  apply theta_anchor_of_psi (by norm_num)
  exact MobiusChebyshev.Anchor30.Cut.psi_close.trans (le_sqrt_of_sq_le (by norm_num))

#print axioms theta_anchor30

end OppermannP2.SchoenfeldUpstream
