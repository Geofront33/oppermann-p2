import LegendreP2.DyadicPrimeMass
import Mathlib.Analysis.Real.Pi.Bounds
import OppermannP2.Analytic.ExplicitChebyshevSmall

namespace OppermannP2.ExplicitChebyshevTail

open Real Chebyshev

/-- The explicit power-saving bound proved by `PsiHalfplane.psi_bound`
in Daugherty–Ryan–Ward, DOI 10.5281/zenodo.23475184. -/
def PsiPowerBound : Prop := ∀ x : ℝ, (2:ℝ)^256 ≤ x →
  |psi x - x| ≤ 700 * x^((61:ℝ)/64)

private theorem theta_error_from_psi {x E : ℝ} (hx : 1 ≤ x) (h : |psi x - x| ≤ E) :
    |theta x - x| ≤ E + 2*sqrt x*log x := by
  calc
    _ = |(psi x - x) - (psi x - theta x)| := by ring_nf
    _ ≤ |psi x - x| + |psi x - theta x| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))]
      exact add_le_add h (psi_sub_theta_le hx)

private theorem power_div_exp_le {L₀ L rate : ℝ} {n : ℕ}
    (L₀pos : 0 < L₀) (above : L₀ ≤ L) (slope : (n:ℝ)/L₀ ≤ rate) :
    L^n / exp (rate*L) ≤ L₀^n / exp (rate*L₀) := by
  have Ll := le_of_lt (L₀pos.trans_le above)
  have tangent : L/L₀ ≤ exp ((L-L₀)/L₀) := by
    have eqn : L/L₀ = ((L-L₀)/L₀) + 1 := by field_simp [L₀pos.ne']; ring
    rw [eqn]
    exact add_one_le_exp _
  have pow := pow_le_pow_left₀ (div_nonneg Ll L₀pos.le) tangent n
  rw [← exp_nat_mul] at pow
  have expo : (n:ℝ) * ((L-L₀)/L₀) ≤ rate*(L-L₀) := by
    calc
      _ = ((n:ℝ)/L₀)*(L-L₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr above)
  have prop := pow.trans (exp_le_exp.mpr expo)
  have hL := pow_nonneg L₀pos.le n
  calc
    _ = (L/L₀)^n * L₀^n / exp (rate*L) := by
      rw [div_pow]
      field_simp [L₀pos.ne', (exp_pos _).ne']
    _ ≤ exp (rate*(L-L₀)) * L₀^n / exp (rate*L) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right prop hL) (exp_pos _).le
    _ = _ := by
      rw [show rate*L = rate*(L-L₀) + rate*L₀ by ring, exp_add]
      field_simp [(exp_pos _).ne']

private theorem tail_psi_factor {L : ℝ} (hL : 576 ≤ L) :
    700 * (L^4 / exp ((3/64:ℝ)*L)) ≤ 145 := by
  have comp := power_div_exp_le (n := 4) (rate := (3/64:ℝ))
    (by norm_num) hL (by norm_num)
  have e : (2.7182818283:ℝ)^27 ≤ exp 27 := calc
    _ ≤ (exp 1)^27 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  calc
    _ ≤ 700 * ((576:ℝ)^4 / exp ((3/64:ℝ)*576)) :=
      mul_le_mul_of_nonneg_left comp (by norm_num)
    _ = 700 * ((576:ℝ)^4 / exp 27) := by norm_num
    _ ≤ 700 * ((576:ℝ)^4 / (2.7182818283:ℝ)^27) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) e) (by norm_num)
    _ ≤ _ := by norm_num

private theorem tail_prime_power_factor {L : ℝ} (hL : 576 ≤ L) :
    2 * (L^5 / exp ((1/2:ℝ)*L)) ≤ 1 := by
  have comp := power_div_exp_le (n := 5) (rate := (1/2:ℝ))
    (by norm_num) hL (by norm_num)
  have e : (2:ℝ)^100 ≤ exp 288 := calc
    _ ≤ (exp 1)^100 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
    _ = exp 100 := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  calc
    _ ≤ 2 * ((576:ℝ)^5 / exp ((1/2:ℝ)*576)) :=
      mul_le_mul_of_nonneg_left comp (by norm_num)
    _ = 2 * ((576:ℝ)^5 / exp 288) := by norm_num
    _ ≤ 2 * ((576:ℝ)^5 / (2:ℝ)^100) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) e) (by norm_num)
    _ ≤ _ := by norm_num

/-- The formal power-saving estimate for `ψ`, together with the prime-power
correction in Mathlib, yields a stronger constant than Quartic Theta at
every real argument at least `2^831`. -/
theorem theta_tail_of_psi_power (h : PsiPowerBound) {x : ℝ} (hx : (2:ℝ)^831 ≤ x) :
    |theta x - x| ≤ 146 * x / (log x)^4 := by
  have hx0 : 0 < x := (by positivity : (0:ℝ) < 2^831).trans_le hx
  have hx1 : 1 ≤ x := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hx
  have hx256 : (2:ℝ)^256 ≤ x := (pow_le_pow_right₀ (by norm_num) (by decide)).trans hx
  let L := log x
  have above : 576 ≤ L := by
    have lg := log_le_log (by positivity : (0:ℝ) < 2^831) hx
    rw [log_pow] at lg
    norm_num only [Nat.cast_ofNat] at lg
    linarith only [lg, log_two_gt_d9]
  have Lpos : 0 < L := by linarith only [above]
  have total := theta_error_from_psi hx1 (h x hx256)
  have rpow_eq : x^((61:ℝ)/64) = x / exp ((3/64:ℝ)*L) := by
    apply (eq_div_iff (exp_pos _).ne').mpr
    rw [rpow_def_of_pos hx0, ← exp_add,
      show log x * (61/64:ℝ) + (3/64:ℝ)*L = log x by dsimp [L]; ring, exp_log hx0]
  have sqrt_eq : sqrt x = x / exp ((1/2:ℝ)*L) := by
    apply (eq_div_iff (exp_pos _).ne').mpr
    rw [sqrt_eq_rpow, rpow_def_of_pos hx0, ← exp_add,
      show log x * (1/2:ℝ) + (1/2:ℝ)*L = log x by dsimp [L]; ring, exp_log hx0]
  have h₁ := tail_psi_factor above
  have h₂ := tail_prime_power_factor above
  apply (le_div_iff₀ (pow_pos Lpos 4)).mpr
  calc
    _ ≤ (700*x^((61:ℝ)/64) + 2*sqrt x*L)*L^4 :=
      mul_le_mul_of_nonneg_right total (by positivity)
    _ = (700 * (L^4 / exp ((3/64:ℝ)*L)) + 2 * (L^5 / exp ((1/2:ℝ)*L))) * x := by
      rw [rpow_eq, sqrt_eq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h₁, h₂]) hx0.le

/-- The portion of Dusart's quartic estimate supplied by the power-saving
bound, with the exact constant used by the sieve. -/
theorem theta4_tail_of_psi_power (h : PsiPowerBound) {x : ℝ} (hx : (2:ℝ)^831 ≤ x) :
    |theta x - x| ≤ 151.3 * x / (log x)^4 := by
  have h0 : 0 ≤ x := (by positivity : (0:ℝ) ≤ 2^831).trans hx
  exact (theta_tail_of_psi_power h hx).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) h0) (by positivity))

/-- Assemble the global quartic estimate from the large-height proof and
the remaining compact range. -/
theorem theta4_of_psi_power (h : PsiPowerBound)
    (hfinite : ∀ x : ℝ, 2 ≤ x → x < (2:ℝ)^831 →
      |theta x - x| ≤ 151.3 * x / (log x)^4) : LegendreP2.DyadicPrimeMass.Theta4 := by
  intro x hx
  rcases lt_or_ge x ((2:ℝ)^831) with lo | hi
  · exact hfinite x hx lo
  · exact theta4_tail_of_psi_power h hi


/-- A square-root bound with constant 2 implies the quartic bound without
any loss at the small end of its range. The maximum of
`(log x)^4 / sqrt x` is attained at `log x = 8`. -/
theorem theta4_of_sqrt_error {x : ℝ} (hx : 1 < x)
    (h : |theta x - x| ≤ 2 * sqrt x) :
    |theta x - x| ≤ 151.3 * x / (log x)^4 := by
  let L := log x
  have lp : 0 < L := log_pos hx
  have x0 : 0 < x := by linarith only [hx]
  have tang : L/8 ≤ exp ((L-8)/8) := by
    have eqn : L/8 = ((L-8)/8) + 1 := by ring
    rw [eqn]
    exact add_one_le_exp _
  have p := pow_le_pow_left₀ (by positivity : 0 ≤ L/8) tang 4
  rw [← exp_nat_mul, show (↑(4:ℕ):ℝ)*((L-8)/8) = L/2-4 by push_cast; ring] at p
  have r : L^4 ≤ (8:ℝ)^4 * (exp (L/2) / exp 4) := by
    rw [exp_sub] at p
    rw [div_pow] at p
    have q := (div_le_iff₀ (by norm_num : (0:ℝ) < 8^4)).mp p
    simpa only [mul_comm] using q
  have er : (2.7182818283:ℝ)^4 ≤ exp 4 := calc
    _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  have budget : (2:ℝ)*8^4/exp 4 ≤ 151.3 := by
    apply (div_le_iff₀ (exp_pos _)).mpr
    exact (by norm_num : (2:ℝ)*8^4 ≤ 151.3*(2.7182818283:ℝ)^4).trans
      (mul_le_mul_of_nonneg_left er (by norm_num))
  have root : exp (L/2) = sqrt x := by
    rw [sqrt_eq_rpow, rpow_def_of_pos x0]
    congr 1
    dsimp [L]
    ring
  rw [root] at r
  apply (le_div_iff₀ (pow_pos lp 4)).mpr
  calc
    _ ≤ (2*sqrt x) * L^4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (2*sqrt x) * (8^4 * (sqrt x / exp 4)) :=
      mul_le_mul_of_nonneg_left r (by positivity)
    _ = (2*8^4/exp 4)*(sqrt x)^2 := by ring
    _ = (2*8^4/exp 4)*x := by rw [sq_sqrt x0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right budget x0.le

/-- The Büthe range covers all intermediate values through ten quintillion.
The remaining compact check above that point can be combined with the
formal power-saving proof at the large end. -/
theorem theta4_of_sqrt_and_psi (hpsi : PsiPowerBound)
    (hsqrt : ∀ x : ℝ, 1423 ≤ x → x ≤ 10^19 → |theta x - x| ≤ 2 * sqrt x)
    (hsmall : ∀ x : ℝ, 2 ≤ x → x < 1423 → |theta x - x| ≤ 151.3 * x / (log x)^4)
    (hgap : ∀ x : ℝ, 10^19 < x → x < (2:ℝ)^831 →
      |theta x - x| ≤ 151.3 * x / (log x)^4) : LegendreP2.DyadicPrimeMass.Theta4 := by
  apply theta4_of_psi_power hpsi
  intro x hx hpeak
  rcases lt_or_ge x 1423 with small | large
  · exact hsmall x hx small
  · rcases le_or_gt x (10^19) with medium | big
    · exact theta4_of_sqrt_error (by linarith only [hx]) (hsqrt x large medium)
    · exact hgap x big hpeak

private theorem theta4_of_sqrt_log_sq_at {x C : ℝ} (xp : 0 ≤ x) (lp : 0 < log x)
    (bound : |theta x-x| ≤ C*sqrt x*(log x)^2)
    (envelope : C*(log x)^6 ≤ 151.3*sqrt x) :
    |theta x-x| ≤ 151.3*x/(log x)^4 := by
  apply (le_div_iff₀ (pow_pos lp 4)).mpr
  calc
    _ ≤ (C*sqrt x*(log x)^2)*(log x)^4 := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = sqrt x*(C*(log x)^6) := by ring
    _ ≤ sqrt x*(151.3*sqrt x) := mul_le_mul_of_nonneg_left envelope (sqrt_nonneg x)
    _ = 151.3*x := by rw [show sqrt x*(151.3*sqrt x) = 151.3*(sqrt x)^2 by ring, sq_sqrt xp]

/-- A square-root estimate with two logarithms supplies the quartic
sieve bound from `2^28` onward. -/
theorem theta4_of_sqrt_log_sq {x : ℝ} (hx : (2:ℝ)^28 ≤ x)
    (h : |theta x - x| ≤ sqrt x * (log x)^2 / (8*π)) :
    |theta x - x| ≤ 151.3 * x / (log x)^4 := by
  have xp : 0 < x := (by positivity : (0:ℝ) < 2^28).trans_le hx
  have lh := log_le_log (show 0 < (2:ℝ)^28 by positivity) hx
  rw [log_pow] at lh
  have large : (19 : ℝ) ≤ log x := by norm_num at lh; linarith only [lh, log_two_gt_d9]
  have lp : 0 < log x := by linarith only [large]
  have monotone := power_div_exp_le (n := 6) (rate := (1/2:ℝ)) (by norm_num) large (by norm_num)
  have e9 : (2.7182818283 : ℝ)^9 ≤ exp 9 := calc
    _ ≤ (exp 1)^9 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  have eHalf : (13/8 : ℝ) ≤ exp (1/2) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (x := 1/2) (by norm_num) 3)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have e : (2.7182818283 : ℝ)^9 * (13/8) ≤ exp ((1/2:ℝ)*19) := by
    rw [show (1/2:ℝ)*19 = 9+1/2 by norm_num, exp_add]
    exact mul_le_mul e9 eHalf (by norm_num) (exp_pos _).le
  have budget : (19:ℝ)^6 / exp ((1/2:ℝ)*19) ≤ 151.3*(8*π) := by
    apply (div_le_iff₀ (exp_pos _)).mpr
    calc
      _ ≤ 151.3*(8*(3.14:ℝ))*((2.7182818283:ℝ)^9*(13/8)) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith only [pi_gt_d2]) e (by positivity) (by positivity)
  have root : exp ((1/2:ℝ)*log x) = sqrt x := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp, mul_comm (log x)]
  have envelope := (div_le_iff₀ (exp_pos _)).mp (monotone.trans budget)
  rw [root] at envelope
  apply theta4_of_sqrt_log_sq_at (C := (8*π)⁻¹) xp.le lp
  · convert h using 1
    ring
  · rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 8*π)]
    linarith only [envelope]

private theorem psi_sub_theta_le_eighteen {x : ℝ} (hx : 1 ≤ x) :
    psi x-theta x ≤ 18*sqrt x := by
  have logFour : log 4 + 4 ≤ 6 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  have each (d : ℝ) (hd : 2 ≤ d) : psi (x^d⁻¹) ≤ 6*sqrt x := by
    have cast : x^d⁻¹ ≤ sqrt x := by
      rw [sqrt_eq_rpow, one_div]
      exact rpow_le_rpow_of_exponent_le hx (inv_anti₀ (by norm_num) hd)
    exact (psi_le_const_mul_self (by positivity)).trans
      ((mul_le_mul_of_nonneg_right logFour (by positivity)).trans
        (mul_le_mul_of_nonneg_left cast (by norm_num)))
  linarith only [psi_sub_theta_le_psi_add_psi_add_psi x,
    each 2 le_rfl, each 3 (by norm_num), each 5 (by norm_num)]

/-- A square-root prime-power correction reduces the base of the
Schoenfeld-to-Dusart transfer to `2^32`. -/
theorem theta4_of_psi_sqrt_log_sq32 {x : ℝ} (hx : (2:ℝ)^32 ≤ x)
    (h : |psi x-x| ≤ sqrt x*(log x)^2/(8*π)) :
    |theta x-x| ≤ 151.3*x/(log x)^4 := by
  have hx1 : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 2^32).trans hx
  have xp := zero_lt_one.trans_le hx1
  have lh := log_le_log (show 0 < (2:ℝ)^32 by positivity) hx
  rw [log_pow] at lh
  have large : (22:ℝ) ≤ log x := by norm_num at lh; linarith only [lh, log_two_gt_d9]
  have lp : 0 < log x := by linarith only [large]
  let C : ℝ := 1/24 + 18/22^2
  have pos : 0 ≤ C := by dsimp [C]; norm_num
  have base := h.trans (div_le_div_of_nonneg_left (by positivity)
    (by norm_num : (0:ℝ) < 24) (show (24:ℝ) ≤ 8*π by linarith only [pi_gt_d2]))
  have corr : 18*sqrt x ≤ (18/22^2:ℝ)*sqrt x*(log x)^2 := by
    have power := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22) large 2
    have sq := mul_le_mul_of_nonneg_right power (show 0 ≤ (18/22^2:ℝ)*sqrt x by positivity)
    convert sq using 1 <;> ring
  have triangle : |theta x-x| ≤ |psi x-x| + (psi x-theta x) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))]
    convert abs_sub (psi x-x) (psi x-theta x) using 2
    ring
  have bound : |theta x-x| ≤ C*sqrt x*(log x)^2 := by
    dsimp only [C]
    nlinarith only [triangle, base, psi_sub_theta_le_eighteen hx1, corr]
  have e : (2.7182818283:ℝ)^11 ≤ exp (22/2) := calc
    _ ≤ (exp 1)^11 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  have atBase : C*((22:ℝ)^6/exp (22/2)) ≤ 151.3 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) e) pos)
    norm_num [C]
  have decrease := power_div_exp_le (n := 6) (rate := (1/2:ℝ)) (by norm_num) large (by norm_num)
  have env := (mul_le_mul_of_nonneg_left decrease pos).trans
    (by simpa only [show (22:ℝ)/2 = (1/2:ℝ)*22 by ring] using atBase)
  rw [← mul_div_assoc] at env
  have envelope := (div_le_iff₀ (exp_pos _)).mp env
  have root : exp ((1/2:ℝ)*log x) = sqrt x := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp, mul_comm (log x)]
  rw [root] at envelope
  exact theta4_of_sqrt_log_sq_at xp.le lp bound envelope

/-- The explicit square-root bound for `ψ` suffices for the quartic
bound for `θ` starting below the end of the Büthe range. -/
theorem theta4_of_psi_sqrt_log_sq {x : ℝ} (hx : (2:ℝ)^58 ≤ x)
    (h : |psi x - x| ≤ sqrt x * (log x)^2 / (8*π)) :
    |theta x - x| ≤ 151.3*x/(log x)^4 := by
  have hx1 : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 2^58).trans hx
  have xp : 0 < x := zero_lt_one.trans_le hx1
  have lh := log_le_log (show 0 < (2:ℝ)^58 by positivity) hx
  rw [log_pow] at lh
  have large : (40:ℝ) ≤ log x := by norm_num at lh; linarith only [lh, log_two_gt_d9]
  have lp : 0 < log x := by linarith only [large]
  have denom : (24:ℝ) ≤ 8*π := by linarith only [pi_gt_d2]
  have main := div_le_div_of_nonneg_left (by positivity : 0 ≤ sqrt x*(log x)^2)
    (by norm_num : (0:ℝ) < 24) denom
  have correction : 2*log x ≤ (log x)^2/20 := by
    nlinarith only [mul_nonneg lp.le (sub_nonneg.mpr large)]
  have bound : |theta x-x| ≤ (1/8:ℝ)*sqrt x*(log x)^2 := by
    have total := theta_error_from_psi hx1 h
    have corr := mul_le_mul_of_nonneg_left correction (sqrt_nonneg x)
    nlinarith only [total, main, corr, show 0 ≤ sqrt x*(log x)^2 by positivity]
  have base : (2.5:ℝ)^20 ≤ exp 20 := calc
    _ ≤ (exp 1)^20 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  have budget : (40:ℝ)^6 / exp ((1/2:ℝ)*40) ≤ 8*151.3 := by
    apply (div_le_iff₀ (exp_pos _)).mpr
    rw [show (1/2:ℝ)*40 = 20 by norm_num]
    exact (by norm_num : (40:ℝ)^6 ≤ (8*151.3)*(2.5:ℝ)^20).trans
      (mul_le_mul_of_nonneg_left base (by norm_num))
  have decrease := power_div_exp_le (n := 6) (rate := (1/2:ℝ)) (by norm_num) large (by norm_num)
  have envelope := (div_le_iff₀ (exp_pos _)).mp (decrease.trans budget)
  have root : exp ((1/2:ℝ)*log x) = sqrt x := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp, mul_comm (log x)]
  rw [root] at envelope
  exact theta4_of_sqrt_log_sq_at xp.le lp bound (by linarith only [envelope])

/-- The two square-root estimates and the checked small argument range
together supply the quartic estimate on its whole domain. -/
theorem theta4_of_sqrt_and_psi_sqrt_log_sq
    (hpsi : ∀ x : ℝ, (2:ℝ)^58 ≤ x → |psi x-x| ≤ sqrt x*(log x)^2/(8*π))
    (hsqrt : ∀ x : ℝ, 1427 ≤ x → x ≤ 10^19 → |theta x-x| ≤ 2*sqrt x) :
    LegendreP2.DyadicPrimeMass.Theta4 := by
  intro x hx
  rcases lt_or_ge x 1427 with small | large
  · exact ExplicitChebyshevSmall.theta4_small hx small
  · rcases lt_or_ge x ((2:ℝ)^58) with medium | high
    · exact theta4_of_sqrt_error (by linarith only [hx])
        (hsqrt x large (medium.le.trans (by norm_num)))
    · exact theta4_of_psi_sqrt_log_sq high (hpsi x high)

end OppermannP2.ExplicitChebyshevTail
