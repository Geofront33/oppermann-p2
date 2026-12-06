import OppermannP2.Analytic.EulerVolumeUpperFinite
import OppermannP2.Analytic.EulerVolumeUpperTail
import OppermannP2.Analytic.CompactThetaVerified

namespace OppermannP2.EulerVolumeUpper

theorem bound_of_theta4 (h : LegendreP2.DyadicPrimeMass.Theta4) {x : ℝ} (hx : 3 ≤ x) :
    Volume.sieveVolume x * (Real.log x+1/2000) < 281/500 := by
  rcases le_total x ((2:ℝ)^22) with before | beyond
  · exact finite_and_anchor.2 x hx before
  · have eq : ((2^22:ℕ):ℝ) = (2:ℝ)^22 := by norm_cast
    have base : (productScale:ℝ)*Volume.sieveVolume ((2^22:ℕ):ℝ) ≤ 42447883615155861 := by
      rw [eq]
      exact finite_and_anchor.1
    have low : ((2^22:ℕ):ℝ) ≤ x := by simpa only [eq] using beyond
    exact tail h base low

/-- The actual open prime product supplies a uniform upper bound for the Euler product scores. -/
theorem bound {x : ℝ} (hx : 3 ≤ x) :
    Volume.sieveVolume x * (Real.log x+1/2000) < 281/500 :=
  bound_of_theta4 CompactThetaCount.theta4 hx

#print axioms bound

end OppermannP2.EulerVolumeUpper
