import Mathlib.NumberTheory.Chebyshev

/-! The transfer from the three computed ψ bands of Büthe's Table 1 to
the two θ inequalities, using the Costa–Pereira comparisons in Mathlib. -/

namespace OppermannP2.ButheTransfer

open Real Chebyshev

private theorem le_root_of_pow_le {x y : ℝ} (hy : 0 ≤ y) {d : ℕ}
    (hd : d ≠ 0) (h : y^d ≤ x) : y ≤ x^(d:ℝ)⁻¹ := by
  have s := rpow_le_rpow (pow_nonneg hy _) h (by positivity : 0 ≤ (d:ℝ)⁻¹)
  rwa [← rpow_natCast, ← rpow_mul hy, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd), rpow_one] at s

private theorem theta_bracket {x c k₄ k₆ k₅ : ℝ} (hx : 10^7 ≤ x)
    (hc : c ≤ 0.94) (k₄pos : 0 < k₄) (k₆pos : 0 < k₆) (k₅pos : 0 < k₅)
    (fourth : k₄^4 ≤ x) (sixth : k₆^6 ≤ x) (tenth : k₅^10 ≤ x^3)
    (fifthFloor : (100*k₅)^2 ≤ x)
    (upperBudget : c + c/k₄ + 1.1/k₆ + 1.1/k₅ ≤ 0.95)
    (lowerBudget : c + c/k₄ + 0.05 < 1)
    (err : ∀ t : ℝ, 100 ≤ t → t ≤ x → |t-psi t| ≤ c*sqrt t) :
    x-theta x ≤ 1.95*sqrt x ∧ 0.05*sqrt x < x-theta x := by
  have xp : 0 ≤ x := by linarith
  have x1 : 1 ≤ x := by linarith
  have positive : 0 < x := by linarith
  let s := sqrt x
  let u := x^(3:ℝ)⁻¹
  let v := x^(5:ℝ)⁻¹
  have sp : 0 < s := sqrt_pos.mpr positive
  have xMin : 100 ≤ x := (by norm_num : (100:ℝ) ≤ 10^7).trans hx
  have sTop : s ≤ x := by
    change sqrt x ≤ x
    rw [sqrt_eq_rpow]
    conv_rhs => rw [← rpow_one x]
    exact rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have uTop : u ≤ x := by
    dsimp only [u]
    conv_rhs => rw [← rpow_one x]
    exact rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have vTop : v ≤ x := by
    dsimp only [v]
    conv_rhs => rw [← rpow_one x]
    exact rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have floor : 100*k₅ ≤ s := le_sqrt_of_sq_le fifthFloor
  have sMin : 100 ≤ s := le_sqrt_of_sq_le ((by norm_num : (100:ℝ)^2 ≤ 10^7).trans hx)
  have e := abs_le.mp (err x xMin le_rfl)
  have es := abs_le.mp (err s sMin sTop)
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (err x xMin le_rfl)) sp
  have k₄root : k₄ ≤ sqrt s := by
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    simpa only [← pow_mul] using fourth
  have sqrt_small : sqrt s ≤ s/k₄ := by
    apply (le_div_iff₀ k₄pos).mpr
    calc
      _ ≤ sqrt s * sqrt s := mul_le_mul_of_nonneg_left k₄root (sqrt_nonneg _)
      _ = s := Real.mul_self_sqrt sp.le
  have uSmall : u ≤ s/k₆ := by
    apply (le_div_iff₀ k₆pos).mpr
    have u0 : 0 ≤ u := rpow_nonneg xp _
    calc
      _ ≤ u*x^(6:ℝ)⁻¹ := mul_le_mul_of_nonneg_left
        (le_root_of_pow_le k₆pos.le (d := 6) (by decide) sixth) u0
      _ = s := by
        dsimp only [u,s]
        rw [← rpow_add positive, sqrt_eq_rpow]
        norm_num
  have vSmall : v ≤ s/k₅ := by
    apply (le_div_iff₀ k₅pos).mpr
    have v0 : 0 ≤ v := rpow_nonneg xp _
    have cap := le_root_of_pow_le k₅pos.le (d := 10) (by decide) tenth
    rw [← rpow_natCast, ← rpow_mul xp] at cap
    calc
      _ ≤ v*x^((3:ℕ)*(10:ℝ)⁻¹) := mul_le_mul_of_nonneg_left cap v0
      _ = s := by
        dsimp only [v,s]
        rw [← rpow_add positive, sqrt_eq_rpow]
        norm_num
  have psiUpper {t : ℝ} (ht : t ≤ x) : psi t ≤ 1.1 * max 100 t := by
    let w := max 100 t
    have hw : 100 ≤ w := le_max_left ..
    have wTop : w ≤ x := max_le xMin ht
    have ew := (abs_le.mp (err w hw wTop)).1
    have rt : 10 ≤ sqrt w := le_sqrt_of_sq_le (by linarith only [hw])
    have rtW : sqrt w ≤ w/10 := by
      have q := mul_le_mul_of_nonneg_right rt (sqrt_nonneg w)
      rw [Real.mul_self_sqrt (by linarith only [hw] : 0 ≤ w)] at q
      linarith only [q]
    have small := (mul_le_mul_of_nonneg_right hc (sqrt_nonneg w)).trans
      (mul_le_mul_of_nonneg_left rtW (by norm_num : 0 ≤ (0.94:ℝ)))
    have monotone : psi t ≤ psi w := psi_mono (show t ≤ w from le_max_right 100 t)
    refine monotone.trans ?_
    change psi w ≤ 1.1*w
    linarith only [ew, small, hw]
  have vCut : max 100 v ≤ s/k₅ := max_le ((le_div_iff₀ k₅pos).mpr floor) vSmall
  have uCut : max 100 u ≤ s/k₆ := by
    have uMin : 100 ≤ u := le_root_of_pow_le (by norm_num) (d:=3) (by decide)
      ((by norm_num : (100:ℝ)^3 ≤ 10^7).trans hx)
    rwa [max_eq_right uMin]
  have sqCost := mul_le_mul_of_nonneg_left sqrt_small c0
  have uCost := (psiUpper uTop).trans (mul_le_mul_of_nonneg_left uCut (by norm_num : 0 ≤ (1.1:ℝ)))
  have vCost := (psiUpper vTop).trans (mul_le_mul_of_nonneg_left vCut (by norm_num : 0 ≤ (1.1:ℝ)))
  have up := psi_sub_theta_le_psi_add_psi_add_psi x
  have down := psi_sub_theta_ge_psi_add_psi_add_psi xp
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num, ← sqrt_eq_rpow] at up down
  change psi x-theta x ≤ psi s + psi u + psi v at up
  change psi s + psi u + psi (x^(7:ℝ)⁻¹) ≤ psi x-theta x at down
  have down' : psi s ≤ psi x-theta x := by
    linarith only [down, psi_nonneg u, psi_nonneg (x^(7:ℝ)⁻¹)]
  constructor
  · have budget := mul_le_mul_of_nonneg_right upperBudget sp.le
    simp only [div_eq_mul_inv] at budget sqCost uCost vCost
    nlinarith only [e.2, es.1, sqCost, uCost, vCost, up, budget]
  · have budget := mul_lt_mul_of_pos_right lowerBudget sp
    simp only [div_eq_mul_inv] at budget sqCost
    nlinarith only [e.1, es.2, sqCost, down', budget]

/-- Absolute square-root error through the endpoint of a computed ψ band. -/
def PsiBand (b c : ℝ) : Prop := ∀ t : ℝ, 100 ≤ t → t ≤ b → |t-psi t| ≤ c*sqrt t

/-- The first Büthe transfer needs the `0.81` estimate only up to the
argument being bounded. -/
theorem theta_early_of_psi {b x : ℝ} (early : PsiBand b 0.81) (hx : 10^7 ≤ x) (hi : x ≤ b) :
    x-theta x ≤ 1.95*sqrt x ∧ 0.05*sqrt x < x-theta x := by
  refine theta_bracket (c := 0.81) (k₄ := 55) (k₆ := 14) (k₅ := 30) hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
  · exact (by norm_num : (55:ℝ)^4 ≤ 10^7).trans hx
  · exact (by norm_num : (14:ℝ)^6 ≤ 10^7).trans hx
  · exact (by norm_num : (30:ℝ)^10 ≤ ((10:ℝ)^7)^3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
  · exact (by norm_num : (100*(30:ℝ))^2 ≤ 10^7).trans hx
  · intro t l h
    exact early t l (h.trans hi)

/-- Büthe's three ψ inputs suffice for both θ bounds above `10^7`.
The finite ψ computations and the initial θ certificate remain inputs
to the eventual full range construction. -/
theorem theta_large (early : PsiBand (5*10^10) 0.81) (middle : PsiBand (32*10^12) 0.88)
    (late : PsiBand (10^19) 0.94) {x : ℝ} (hx : 10^7 ≤ x) (hi : x ≤ 10^19) :
    x-theta x ≤ 1.95*sqrt x ∧ 0.05*sqrt x < x-theta x := by
  by_cases h₁ : x ≤ 5*10^10
  · exact theta_early_of_psi early hx h₁
  by_cases h₂ : x ≤ 32*10^12
  · have start : (5:ℝ)*10^8 ≤ x := (by norm_num : (5:ℝ)*10^8 ≤ 5*10^10).trans (le_of_not_ge h₁)
    refine theta_bracket (c := 0.88) (k₄ := 140) (k₆ := 28) (k₅ := 200) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
    · exact (by norm_num : (140:ℝ)^4 ≤ 5*10^8).trans start
    · exact (by norm_num : (28:ℝ)^6 ≤ 5*10^8).trans start
    · exact (by norm_num : (200:ℝ)^10 ≤ (5*10^8)^3).trans (pow_le_pow_left₀ (by norm_num) start 3)
    · exact (by norm_num : (100*(200:ℝ))^2 ≤ 5*10^8).trans start
    · intro t l h
      exact middle t l (h.trans h₂)
  · have start := (le_of_not_ge h₂ : (32:ℝ)*10^12 ≤ x)
    refine theta_bracket (c := 0.94) (k₄ := 2000) (k₆ := 170) (k₅ := 10000) hx (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
    · exact (by norm_num : (2000:ℝ)^4 ≤ 32*10^12).trans start
    · exact (by norm_num : (170:ℝ)^6 ≤ 32*10^12).trans start
    · exact (by norm_num : (10000:ℝ)^10 ≤ (32*10^12)^3).trans (pow_le_pow_left₀ (by norm_num) start 3)
    · exact (by norm_num : (100*(10000:ℝ))^2 ≤ 32*10^12).trans start
    · intro t l h
      exact late t l (h.trans hi)

/-- Combine the initial θ calculation with the three ψ bands. The upper
bound starts at 1427 for real arguments. -/
theorem theta_bounds (early : PsiBand (5*10^10) 0.81) (middle : PsiBand (32*10^12) 0.88)
    (late : PsiBand (10^19) 0.94)
    (smallUpper : ∀ x : ℝ, 1427 ≤ x → x < 10^7 → x-theta x ≤ 1.95*sqrt x)
    (smallLower : ∀ x : ℝ, 1 ≤ x → x < 10^7 → 0.05*sqrt x < x-theta x) :
    (∀ x : ℝ, 1427 ≤ x → x ≤ 10^19 → x-theta x ≤ 1.95*sqrt x) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ 10^19 → 0.05*sqrt x < x-theta x) := by
  constructor
  · intro x lo hi
    rcases lt_or_ge x (10^7) with small | large
    · exact smallUpper x lo small
    · exact (theta_large early middle late large hi).1
  · intro x lo hi
    rcases lt_or_ge x (10^7) with small | large
    · exact smallLower x lo small
    · exact (theta_large early middle late large hi).2

end OppermannP2.ButheTransfer
