import OppermannP2.Analytic.ButheTransfer
import OppermannP2.Analytic.ExplicitChebyshevButheDirect
import OppermannP2.Analytic.ExplicitPrimeEstimates

namespace OppermannP2.ButheTransfer

open Real Chebyshev
open OppermannP2.ExplicitChebyshevButhe

/-- The three finite ψ bands imply Büthe's signed θ bounds with the corrected real cutoff. -/
theorem theta_bounds_from_psi (early : PsiBand (5 * 10^10) 0.81)
    (middle : PsiBand (32 * 10^12) 0.88) (late : PsiBand (10^19) 0.94) :
    (∀ x : ℝ, 1427 ≤ x → x ≤ 10^19 → x - theta x ≤ 1.95 * sqrt x) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ 10^19 → 0.05 * sqrt x < x - theta x) := by
  have cutoff : (10 : ℝ)^7 = 10000000 := by norm_num
  apply theta_bounds early middle late
  · intro x lo hi
    rw [cutoff] at hi
    exact upper_sqrt_direct lo hi.le
  · intro x lo hi
    rw [cutoff] at hi
    exact lower_sign_direct lo hi.le

/-- The project's finite-height root-error input follows from the three finite ψ bands. -/
theorem thetaRoot_of_psi (early : PsiBand (5 * 10^10) 0.81)
    (middle : PsiBand (32 * 10^12) 0.88) (late : PsiBand (10^19) 0.94) :
    ExplicitPrimeEstimates.ThetaRoot := by
  intro x lo hi
  have bounds := theta_bounds_from_psi early middle late
  have upper := bounds.1 x lo hi
  have lower := bounds.2 x (by linarith only [lo]) hi
  unfold LegendreP2.DusartReduction.E
  constructor
  · linarith only [upper]
  · linarith only [lower, sqrt_nonneg x]

#print axioms theta_bounds_from_psi
#print axioms thetaRoot_of_psi

end OppermannP2.ButheTransfer
