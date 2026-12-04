import OppermannP2.Analytic.ExplicitChebyshevTail
import OppermannP2.Analytic.ExplicitPrimeEstimates
import OppermannP2.Analytic.ButheTransfer
import SchoenfeldRH.LargeRH

/-!
This module uses the Schoenfeld proof at commit
`0e52d7b1a83fb548f6395546828a923a2e3d9627`, Lean v4.35.0 and mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
Build `SchoenfeldRH.LargeRH` in that package and prepend its `.olean`
directory to `LEAN_PATH` for the optional check of this module.
-/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev

private theorem psi_bound (rh : RiemannHypothesis) {x : ℝ} (hx : (2:ℝ)^32 ≤ x) :
    |psi x-x| ≤ sqrt x*(log x)^2/(8*π) :=
  (SchoenfeldRH.schoenfeld_large_of_RH rh x ((by norm_num : (30000:ℝ) ≤ 2^32).trans hx)).le

/-- All arguments from `2^32` onward use the checked Schoenfeld estimate. -/
theorem theta4_tail_of_rh32 (rh : RiemannHypothesis) {x : ℝ} (hx : (2:ℝ)^32 ≤ x) :
    |theta x-x| ≤ 151.3*x/(log x)^4 :=
  ExplicitChebyshevTail.theta4_of_psi_sqrt_log_sq32 hx (psi_bound rh hx)

/-- Transfer the kernel-checked Schoenfeld estimate to the range of θ
above `2^58`. The RH hypothesis is the one in Mathlib. -/
theorem theta4_tail_of_rh (rh : RiemannHypothesis) {x : ℝ} (hx : (2:ℝ)^58 ≤ x) :
    |theta x-x| ≤ 151.3*x/(log x)^4 :=
  theta4_tail_of_rh32 rh ((by norm_num : (2:ℝ)^32 ≤ 2^58).trans hx)

/-- Only the compact interval below the Schoenfeld transfer needs a separate
square-root input for the quartic estimate. -/
theorem theta4_of_rh_and_small_sqrt (rh : RiemannHypothesis)
    (small : ∀ x : ℝ, 1427 ≤ x → x < (2:ℝ)^32 → |theta x-x| ≤ 2*sqrt x) :
    LegendreP2.DyadicPrimeMass.Theta4 := by
  intro x hx
  rcases lt_or_ge x 1427 with early | later
  · exact OppermannP2.ExplicitChebyshevSmall.theta4_small hx early
  rcases lt_or_ge x ((2:ℝ)^32) with middle | large
  · exact ExplicitChebyshevTail.theta4_of_sqrt_error (by linarith only [hx]) (small x later middle)
  · exact theta4_tail_of_rh32 rh large

/-- The global quartic estimate follows from the verified small range,
the explicit Büthe input, and Schoenfeld's estimate under Mathlib's RH. -/
theorem theta4_of_rh_and_buthe (rh : RiemannHypothesis)
    (buthe : ExplicitPrimeEstimates.ThetaRoot) : LegendreP2.DyadicPrimeMass.Theta4 := by
  apply theta4_of_rh_and_small_sqrt rh
  intro x lo hi
  obtain ⟨low,up⟩ := buthe x lo (hi.le.trans (by norm_num))
  unfold LegendreP2.DusartReduction.E at low up
  exact abs_le.mpr ⟨by linarith only [low, sqrt_nonneg x],
    up.trans (mul_nonneg (by norm_num) (sqrt_nonneg x))⟩

/-- The remaining finite inputs after the Schoenfeld transfer are the
three ψ bands and the initial θ calculation. -/
theorem theta4_of_rh_and_psi_bands (rh : RiemannHypothesis)
    (early : ButheTransfer.PsiBand (5*10^10) 0.81)
    (middle : ButheTransfer.PsiBand (32*10^12) 0.88)
    (late : ButheTransfer.PsiBand (10^19) 0.94)
    (smallUpper : ∀ x : ℝ, 1427 ≤ x → x < 10^7 → x-theta x ≤ 1.95*sqrt x)
    (smallLower : ∀ x : ℝ, 1 ≤ x → x < 10^7 → 0.05*sqrt x < x-theta x) :
    LegendreP2.DyadicPrimeMass.Theta4 := by
  have bounds := ButheTransfer.theta_bounds early middle late smallUpper smallLower
  apply theta4_of_rh_and_buthe rh
  intro x lo hi
  have lower := bounds.1 x lo hi
  have upper := bounds.2 x (by linarith only [lo]) hi
  unfold LegendreP2.DusartReduction.E
  constructor
  · linarith only [lower]
  · linarith only [upper, sqrt_nonneg x]

end OppermannP2.SchoenfeldUpstream
