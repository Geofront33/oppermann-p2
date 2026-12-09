import OppermannP2.Analytic.HalfTentFourier

/-! Two exact representations of the same nonzero Fourier mode. The
diagonal uses its sinc amplitude, and correlations may expand its two
phase shifts independently. -/

namespace OppermannP2.SincSecondMode

open Real LegendreP2.Bilinear MeasureTheory intervalIntegral
open scoped ComplexConjugate

noncomputable section

def sincSquare (u : ℝ) : ℝ := (sin (π*u)/(π*u))^2

def normalizedMode (x u : ℝ) : ℂ := (sincSquare u : ℂ)*phase x

theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  have zero : phase 0 = 1 := by simp [phase]
  simpa only [zero_sub,zero,one_mul] using (phase_difference 0 x).symm

private theorem centered_difference (x u : ℝ) :
    2*phase x-phase (x+u)-phase (x-u) = ((4*sin (π*u)^2:ℝ):ℂ)*phase x := by
  have symmetric : phase u+phase (-u) = ((2*cos (2*π*u):ℝ):ℂ) := by
    unfold phase
    rw [show 2*π*(-u) = -(2*π*u) by ring,Complex.exp_mul_I,Complex.exp_mul_I]
    rw [←Complex.ofReal_cos,←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_sin,
      cos_neg,sin_neg]
    push_cast
    ring
  have halfAngle : 1-cos (2*π*u) = 2*sin (π*u)^2 := by
    rw [show 2*π*u = 2*(π*u) by ring,Real.cos_two_mul']
    nlinarith only [Real.sin_sq_add_cos_sq (π*u)]
  have combined : (2:ℂ) - (phase u+phase (-u)) = ((4*sin (π*u)^2:ℝ):ℂ) := by
    rw [symmetric]
    exact_mod_cast (show (2:ℝ)-2*cos (2*π*u) = 4*sin (π*u)^2 by linarith only [halfAngle])
  rw [phase_add,sub_eq_add_neg x u,phase_add,←combined]
  ring

theorem normalizedMode_three_phases (x : ℝ) {u : ℝ} (hu : u ≠ 0) :
    normalizedMode x u =
      (2*phase x-phase (x+u)-phase (x-u))/(4*(π:ℂ)^2*(u:ℂ)^2) := by
  rw [centered_difference]
  unfold normalizedMode sincSquare
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hu]

theorem normalizedMode_average (x : ℝ) {u : ℝ} (hu : u ≠ 0) :
    normalizedMode x u = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, phase (x+u*(s-t)) := by
  rw [average_phase x hu,normalizedMode_three_phases x hu]

theorem normalizedMode_self (x u : ℝ) :
    normalizedMode x u * conj (normalizedMode x u) = ((sincSquare u)^2:ℝ) := by
  unfold normalizedMode
  rw [map_mul,Complex.conj_ofReal]
  have zero : phase 0 = 1 := by simp [phase]
  rw [show (sincSquare u:ℂ)*phase x*((sincSquare u:ℂ)*conj (phase x)) =
      (sincSquare u:ℂ)^2*(phase x*conj (phase x)) by ring,
    phase_difference,sub_self,zero,mul_one,Complex.ofReal_pow]

theorem normalizedMode_eq_fourier {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (c : ℝ)
    {k : ℤ} (hk : k ≠ 0) :
    halfTentHighMode r d c k = ((r:ℝ)/d:ℝ) * normalizedMode ((k:ℝ)*(c/d)) ((k:ℝ)*r/d) := by
  have nonzero : (k:ℝ)*r/d ≠ 0 := div_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hr.ne')) (Nat.cast_ne_zero.mpr hd.ne')
  rw [normalizedMode_three_phases _ nonzero]
  unfold halfTentHighMode
  rw [show (k:ℝ)*(c/d)+(k:ℝ)*r/d = k*((c+r)/d) by ring,
    show (k:ℝ)*(c/d)-(k:ℝ)*r/d = k*((c-r)/d) by ring]
  push_cast
  field_simp [Int.cast_ne_zero.mpr hk, Nat.cast_ne_zero.mpr hr.ne', Nat.cast_ne_zero.mpr hd.ne',
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

#print axioms normalizedMode_eq_fourier
#print axioms normalizedMode_average
#print axioms normalizedMode_self

end
end OppermannP2.SincSecondMode
