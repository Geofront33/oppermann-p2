import OppermannP2.Analytic.MobiusPsiCut29Verified
import OppermannP2.Analytic.SchoenfeldShortIntegrated
import OppermannP2.Analytic.TailPrimeInputsRH

/-! The exact dyadic Chebyshev checkpoint needed by the first two missing
refined joint reciprocal-prime groups. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev

abbrev ThetaAnchor (x : ℝ) : Prop :=
  -3*sqrt x ≤ theta x-x ∧ theta x-x ≤ sqrt x

theorem theta_anchor_of_psi {x : ℝ} (height : (2:ℝ)^25 ≤ x)
    (size : |psi x-x| ≤ sqrt x) : ThetaAnchor x := by
  have ⟨lo,hi⟩ := abs_le.mp size
  have power := prime_power_cap TailPrimeInputsRH.rh height
  have order := theta_le_psi x
  exact ⟨by linarith only [lo,power],by linarith only [hi,order]⟩

theorem theta_anchor29 : ThetaAnchor ((2:ℝ)^29) := by
  apply theta_anchor_of_psi (by norm_num)
  exact MobiusChebyshev.Anchor29.Cut.psi_close.trans (le_sqrt_of_sq_le (by norm_num))

#print axioms theta_anchor29

end OppermannP2.SchoenfeldUpstream
