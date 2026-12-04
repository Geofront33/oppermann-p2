import OppermannP2.Analytic.BrunFourier

/-! Transport asymmetric low and high coefficients to a shifted Fourier aspect. -/

namespace OppermannP2.BrunFourier

open Real
open LegendreP2.TentFourier

theorem combine_shifted_modes {v u n M L k dilation factor : ℝ}
    (hp : 0<n) (m : 0<M) (l : 0<L) (kk : k≠0) (u0 : 0≤u)
    (dp : 0<dilation) (fp : 0≤factor) (highFits : 1≤factor*dilation)
    (low : v≤n/(M*L)*(factor/dilation*u))
    (high : v≤4*M*L/(Real.pi^2*k^2*n)*u) :
    v≤factor*(omega (dilation*(M*L/n)) k*u/2) := by
  have shiftedLow : v≤n/((dilation*M)*L)*(factor*u) := by
    refine low.trans_eq ?_
    field_simp
  have shiftedHigh : v≤4*(dilation*M)*L/(Real.pi^2*k^2*n)*(factor*u) := by
    refine high.trans ?_
    calc
      _ ≤ 4*M*L/(Real.pi^2*k^2*n)*((factor*dilation)*u) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left u0 highFits) (by positivity)
      _ = _ := by ring
  have weighted := combine_modes hp (mul_pos dp m) l kk (mul_nonneg fp u0) shiftedLow shiftedHigh
  convert weighted using 1
  ring_nf

theorem shifted_majorant {S a b c u dilation growth : ℝ}
    (hs : 0 < S) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hu : 0<u)
    (dilation_ge : 1≤dilation) (growth_ge : 1≤growth)
    (grows : sqrt dilation ≤ growth^2) :
    sqrt (halfTentMajorantSquare S a b c (dilation*u)) ≤
      growth*sqrt (halfTentMajorantSquare S a b c u) := by
  have dp : 0<dilation := zero_lt_one.trans_le dilation_ge
  have gp : 0<growth := zero_lt_one.trans_le growth_ge
  have square_ge : 1≤growth^2 := one_le_pow₀ growth_ge
  have positive : sqrt (dilation*u) ≤ growth^2*sqrt u := by
    rw [sqrt_mul dp.le]
    exact mul_le_mul_of_nonneg_right grows (sqrt_nonneg _)
  have negative : (sqrt (dilation*u))⁻¹ ≤ growth^2*(sqrt u)⁻¹ := by
    have root : sqrt u ≤ sqrt (dilation*u) := sqrt_le_sqrt (le_mul_of_one_le_left hu.le dilation_ge)
    exact (inv_anti₀ (sqrt_pos.2 hu) root).trans (le_mul_of_one_le_left (by positivity) square_ge)
  have second := mul_le_mul_of_nonneg_left positive
    (show 0≤8*b*((3/2)*sqrt S) by positivity)
  have third := mul_le_mul_of_nonneg_left negative
    (show 0≤(128/3:ℝ)*c*(sqrt S)⁻¹ by positivity)
  have square :
      halfTentMajorantSquare S a b c (dilation*u) ≤
        growth^2*halfTentMajorantSquare S a b c u := by
    unfold halfTentMajorantSquare
    linarith only [le_mul_of_one_le_left ha square_ge,second,third]
  exact (sqrt_le_sqrt square).trans_eq (by rw [sqrt_mul (sq_nonneg _), sqrt_sq gp.le])

#print axioms combine_shifted_modes
#print axioms shifted_majorant

end OppermannP2.BrunFourier
