import OppermannP2.Analytic.ScoreSieveDyadicBudgetReciprocal
import OppermannP2.Analytic.ScoreSieveDyadicBudgetWheel

/-! Absorb the dyadic moments to obtain the scalar D7 prices. -/

namespace OppermannP2.ScoreSieveDyadicBudget

open Finset Real LegendreP2.FullScore

noncomputable section

/-- Common upper scale for the reciprocal interactions, allowing the
unfolded and folded choices of the balancing parameter. -/
def interactionScale (X radius : ℝ) (k : Cell) : ℝ :=
  max (diagonalScale k) (max ((8 / 3) * positiveScale X radius k) (reciprocalScale X k))

def unfoldedPrice (X radius : ℝ) (k : Cell) : ℝ :=
  3.64 * (diagonalScale k + 1.415 * reciprocalScale X k) +
    4.94 * positiveScale X radius k +
    50 * 1.19 * sqrt (interactionScale X radius k * reciprocalScale X k)

def foldedPrice (X radius : ℝ) (k : Cell) : ℝ :=
  0.0083 * (4 * (diagonalScale k + 1.415 * reciprocalScale X k) +
    16 * positiveScale X radius k) +
    (5.7 * 0.000061) * (50 * 1.19) * sqrt (interactionScale X radius k * reciprocalScale X k)

theorem unfoldedPrice_le_of_adaptive {X radius : ℝ} (xp : 0 < X) (rp : 0 < radius)
    (k : Cell) :
    3.64 * (diagonalScale k + reciprocalScale X k) + 4.94 * positiveScale X radius k +
      50 * sqrt (balanceScale X radius k * reciprocalScale X k) ≤ unfoldedPrice X radius k := by
  have he : 0 ≤ reciprocalScale X k := sqrt_nonneg _
  have hc : 0 ≤ positiveScale X radius k := by unfold positiveScale area row col; positivity
  have hscale : balanceScale X radius k ≤ interactionScale X radius k := by
    unfold balanceScale interactionScale
    apply max_le_max le_rfl (max_le_max _ le_rfl)
    exact mul_le_mul_of_nonneg_right (by norm_num) hc
  have hroot := sqrt_le_sqrt (mul_le_mul_of_nonneg_right hscale he)
  unfold unfoldedPrice
  linarith only [hroot, he, sqrt_nonneg (interactionScale X radius k * reciprocalScale X k)]

/-- Sum price contributions from the actual common moduli of one box. Each
individual contribution uses its own ceiling-inflation class. -/
theorem folded_price_sum_le {X radius : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) (rp : 0 < radius)
    (k : Cell) {P : ℕ} (hP : X ^ (0.02 : ℝ) ≤ P) (hdiv : 16 ∣ P)
    (E : Finset ℕ) (hE : ∀ e ∈ E, 3998 ≤ e ∧ Nat.Coprime e 210) (cost : ℕ → ℝ)
    (hc : ∀ e ∈ E, cost e ≤
      ((if e ≤ P / 16 then (1.1 : ℝ) else 2.83) * (e : ℝ) ^ (-(3 / 2) : ℝ)) *
        (4 * (diagonalScale k + 1.415 * reciprocalScale X k) + 16 * positiveScale X radius k) +
      (5.7 * (e : ℝ) ^ (-(2 : ℝ))) *
        ((50 * 1.19) * sqrt (interactionScale X radius k * reciprocalScale X k))) :
    (∑ e ∈ E, cost e) ≤ foldedPrice X radius k := by
  let d := 4 * (diagonalScale k + 1.415 * reciprocalScale X k) + 16 * positiveScale X radius k
  let b := (50 * 1.19) * sqrt (interactionScale X radius k * reciprocalScale X k)
  let a (e : ℕ) := (if e ≤ P / 16 then (1.1 : ℝ) else 2.83) * (e : ℝ) ^ (-(3 / 2) : ℝ)
  have hd : 0 ≤ d := by dsimp [d, diagonalScale, reciprocalScale, positiveScale, area, row, col]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have principal := mul_le_mul_of_nonneg_right (folded_principal_mass xp hL hP hdiv E hE) hd
  have reciprocal := mul_le_mul_of_nonneg_left (wheel_two E hE) (by norm_num : (0 : ℝ) ≤ 5.7)
  calc
    _ ≤ ∑ e ∈ E, (a e * d + 5.7 * (e : ℝ) ^ (-(2 : ℝ)) * b) := sum_le_sum hc
    _ = (∑ e ∈ E, a e) * d + (5.7 * ∑ e ∈ E, (e : ℝ) ^ (-(2 : ℝ))) * b := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
    _ ≤ _ := by
      unfold foldedPrice
      change _ ≤ 0.0083 * d + (5.7 * 0.000061) * (50 * 1.19) *
        sqrt (interactionScale X radius k * reciprocalScale X k)
      rw [mul_assoc (5.7 * 0.000061)]
      exact add_le_add principal (mul_le_mul_of_nonneg_right reciprocal hb)

theorem diagonal_split (k : Cell) :
    diagonalScale k ≤ sqrt (area k * col k) + sqrt (area k * row k) := by
  unfold diagonalScale
  rcases le_total (row k) (col k) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (sqrt_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_left (sqrt_nonneg _)

private theorem one_le_X {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) : 1 ≤ X :=
  one_le_exp_iff.mpr (show 0 ≤ log X by linarith) |>.trans_eq (exp_log xp)

theorem interaction_scale_le {X radius : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    (hr : 0.4851 * sqrt X ≤ radius) {K : Finset Cell} (g : Footprint X K)
    {k : Cell} (hk : k ∈ K) :
    interactionScale X radius k ≤ X ^ beta := by
  have hx := one_le_X xp hL
  unfold interactionScale
  refine max_le ?_ (max_le ?_ ((reciprocal_point xp g hk).trans
    (rpow_le_rpow_of_exponent_le hx (by norm_num))))
  · unfold diagonalScale
    rcases le_total (row k) (col k) with h | h
    · rw [max_eq_right h]
      exact (sqrt_le_sqrt (g.columnArea k hk)).trans_eq (sqrt_sq (rpow_nonneg xp.le _))
    · rw [max_eq_left h]
      exact (row_point xp g hk).trans (rpow_le_rpow_of_exponent_le hx (by norm_num))
  · apply (mul_le_mul_of_nonneg_left (positive_point xp hr g hk) (by norm_num)).trans
    rw [← mul_assoc, ← le_div_iff₀ (rpow_pos_of_pos xp _), ← rpow_sub xp]
    rw [rpow_def_of_pos xp]
    have he := Real.add_one_le_exp (log X * (beta - positiveExponent))
    have h : (log X) * (beta - positiveExponent) ≥ 1430 * (beta - positiveExponent) :=
      mul_le_mul_of_nonneg_right hL (by norm_num)
    apply le_trans _ he
    norm_num at h ⊢
    linarith only [h]

private theorem exp_twelve_lower : (100000 : ℝ) ≤ exp 12 := by
  have h : (317 : ℝ) ≤ exp 6 := by
    apply le_trans _ (sum_le_exp_of_nonneg (x := 6) (by norm_num) 9)
    norm_num [sum_range_succ, Nat.factorial_succ]
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 317) h 2
  rw [← exp_nat_mul, show (2 : ℕ) * (6 : ℝ) = 12 by norm_num] at hh
  exact (by norm_num : (100000 : ℝ) ≤ 317 ^ 2).trans hh

private theorem quadratic_decay {L d : ℝ} (hl : 1430 ≤ L) (hd : 2 / 1430 ≤ d) :
    L ^ 2 * exp (-d * L) ≤ (1430 : ℝ) ^ 2 * exp (-d * 1430) := by
  have lp : 0 ≤ L := by linarith
  have hi : L / 1430 ≤ exp ((L - 1430) / 1430) := by
    have h := add_one_le_exp ((L - 1430) / 1430)
    rwa [show (L - 1430) / 1430 + 1 = L / 1430 by ring] at h
  have hp := pow_le_pow_left₀ (div_nonneg lp (by norm_num)) hi 2
  rw [← exp_nat_mul] at hp
  have hexp : (2 : ℕ) * ((L - 1430) / 1430) + -d * L ≤ -d * 1430 := by
    have hh := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hl)
    push_cast
    linarith only [hh]
  calc
    _ = (1430 : ℝ) ^ 2 * (L / 1430) ^ 2 * exp (-d * L) := by ring
    _ ≤ (1430 : ℝ) ^ 2 * exp ((2 : ℕ) * ((L - 1430) / 1430)) * exp (-d * L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (exp_nonneg _)
    _ = (1430 : ℝ) ^ 2 * exp ((2 : ℕ) * ((L - 1430) / 1430) + -d * L) := by
      rw [exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by norm_num)

private theorem reciprocal_power_saving {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) :
    (log X) ^ 2 * X ^ reciprocalExponent ≤ 0.001 * X ^ diagonalExponent := by
  let d : ℝ := diagonalExponent - reciprocalExponent
  have hdecay := quadratic_decay (d := d) hL (by norm_num [d])
  have e24 : (100000 : ℝ) ^ 2 ≤ exp 24 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100000) exp_twelve_lower 2
    rwa [← exp_nat_mul, show (2 : ℕ) * (12 : ℝ) = 24 by norm_num] at h
  have hE : (100000 : ℝ) ^ 2 ≤ exp (d * 1430) :=
    e24.trans (exp_le_exp.mpr (by norm_num [d]))
  have hstart : (1430 : ℝ) ^ 2 * exp (-d * 1430) ≤ 0.001 := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr
      ((by norm_num : (1430 : ℝ) ^ 2 ≤ 0.001 * 100000 ^ 2).trans
        (mul_le_mul_of_nonneg_left hE (by norm_num)))
  have hdec := hdecay.trans hstart
  have hpow : X ^ reciprocalExponent = X ^ diagonalExponent * exp (-d * log X) := by
    rw [rpow_def_of_pos xp, rpow_def_of_pos xp, ← exp_add]
    congr 1
    dsimp only [d]
    ring
  rw [hpow, mul_left_comm ((log X) ^ 2), mul_comm (0.001 : ℝ)]
  exact mul_le_mul_of_nonneg_left hdec (rpow_nonneg xp.le _)

private theorem interaction_power_saving {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) :
    X ^ ((beta + reciprocalExponent) / 2) ≤ 0.00001 * X ^ diagonalExponent := by
  rw [← div_le_iff₀ (rpow_pos_of_pos xp _), ← rpow_sub xp]
  let d : ℝ := diagonalExponent - (beta + reciprocalExponent) / 2
  have hd : 0 ≤ d := by norm_num [d]
  rw [show (beta + reciprocalExponent) / 2 - diagonalExponent = -d by dsimp [d]; ring,
    rpow_neg xp.le, rpow_def_of_pos xp]
  have hexp : 100000 ≤ exp (log X * d) :=
    exp_twelve_lower.trans (exp_le_exp.mpr
      ((by norm_num [d] : (12 : ℝ) ≤ 1430 * d).trans (mul_le_mul_of_nonneg_right hL hd)))
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 100000) hexp).trans_eq (by norm_num)

theorem dyadic_minor_sums {X radius : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    (hr : 0.4851 * sqrt X ≤ radius) {K : Finset Cell} (g : Footprint X K) :
    (∑ k ∈ K, (sqrt (area k * row k) + 1.415 * reciprocalScale X k)) ≤
      0.0007 * X ^ diagonalExponent ∧
    (∑ k ∈ K, sqrt (interactionScale X radius k * reciprocalScale X k)) ≤
      0.00029 * X ^ diagonalExponent := by
  have hc := (grid_size xp hL g).1
  have hx := one_le_X xp hL
  constructor
  · calc
      _ ≤ ∑ _k ∈ K, (1 + 1.415) * X ^ reciprocalExponent := by
        apply sum_le_sum
        intro k hk
        have hr := (row_point xp g hk).trans (rpow_le_rpow_of_exponent_le hx
          (show rowExponent ≤ reciprocalExponent by norm_num))
        have hc := reciprocal_point xp g hk
        linarith only [hr, hc]
      _ = (K.card : ℝ) * ((1 + 1.415) * X ^ reciprocalExponent) := by
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ (0.38 * log X * (0.70 * log X)) * ((1 + 1.415) * X ^ reciprocalExponent) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (0.38 * 0.70 * (1 + 1.415)) * ((log X)^2 * X ^ reciprocalExponent) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (reciprocal_power_saving xp hL)
          (by norm_num : (0 : ℝ) ≤ 0.38 * 0.70 * (1 + 1.415))
        nlinarith only [h, rpow_nonneg xp.le diagonalExponent]
  · calc
      _ ≤ ∑ k ∈ K, sqrt (X ^ beta) * sqrt (reciprocalScale X k) := by
        apply sum_le_sum
        intro k hk
        rw [← sqrt_mul (rpow_nonneg xp.le _)]
        exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right (interaction_scale_le xp hL hr g hk)
          (sqrt_nonneg _))
      _ = sqrt (X ^ beta) * ∑ k ∈ K, sqrt (reciprocalScale X k) := (mul_sum ..).symm
      _ ≤ sqrt (X ^ beta) * (29 * X ^ (reciprocalExponent / 2)) :=
        mul_le_mul_of_nonneg_left (reciprocal_root_sum xp g) (sqrt_nonneg _)
      _ = 29 * X ^ ((beta + reciprocalExponent) / 2) := by
        rw [sqrt_eq_rpow, ← rpow_mul xp.le,
          show beta * (1 / 2 : ℝ) = beta / 2 by ring, mul_left_comm, ← rpow_add xp]
        congr 2
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (interaction_power_saving xp hL)
          (by norm_num : (0 : ℝ) ≤ 29)
        linarith only [h]

/-- Tapered D7 aggregate below the crossing threshold. -/
theorem below_price_sum {X radius : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    (hr : 0.4851 * sqrt X ≤ radius) {K : Finset Cell} (g : Footprint X K) :
    (∑ k ∈ K, unfoldedPrice X radius k) ≤
      175 * X ^ positiveExponent + (9 * log X + 1) * X ^ beta := by
  have hC := positive_sum xp hr K g
  have hcol := below_column_sum xp hL K g
  have hm := dyadic_minor_sums xp hL hr g
  have hD := rpow_le_rpow_of_exponent_le (one_le_X xp hL)
    (show diagonalExponent ≤ beta by norm_num)
  have hB : (∑ k ∈ K, (diagonalScale k + 1.415 * reciprocalScale X k)) ≤
      (2.4 * log X) * X ^ beta + 0.0007 * X ^ diagonalExponent := by
    calc
      _ ≤ ∑ k ∈ K, (sqrt (area k * col k) + (sqrt (area k * row k) + 1.415 * reciprocalScale X k)) :=
        sum_le_sum fun k _ => by linarith only [diagonal_split k]
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hcol hm.1
  have hLp : 0 ≤ log X * X ^ beta := mul_nonneg (by linarith) (rpow_nonneg xp.le _)
  have hsum : (∑ k ∈ K, unfoldedPrice X radius k) =
      3.64 * (∑ k ∈ K, (diagonalScale k + 1.415 * reciprocalScale X k)) +
        4.94 * (∑ k ∈ K, positiveScale X radius k) +
        (50 * 1.19) * (∑ k ∈ K, sqrt (interactionScale X radius k * reciprocalScale X k)) := by
    simp only [unfoldedPrice, mul_add, sum_add_distrib, mul_sum]
  rw [hsum]
  nlinarith only [hB, hC, hm.2, hD, hLp, rpow_nonneg xp.le beta,
    rpow_nonneg xp.le positiveExponent]

/-- Tapered D7 aggregate for the crossed boxes, including all eligible
common-modulus folds whose short axes are at least (X^{.02}). -/
theorem crossed_price_sum {X radius : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    (hr : 0.4851 * sqrt X ≤ radius) {K : Finset Cell} (g : Footprint X K)
    (hcross : ∀ k ∈ K, X ^ physicalAlpha / 2 ≤ row k) :
    (∑ k ∈ K, (unfoldedPrice X radius k + foldedPrice X radius k)) ≤
      37 * X ^ diagonalExponent + 180 * X ^ positiveExponent := by
  have hC := positive_sum xp hr K g
  have hcol := crossed_column_sum xp K g hcross
  have hm := dyadic_minor_sums xp hL hr g
  have hB : (∑ k ∈ K, (diagonalScale k + 1.415 * reciprocalScale X k)) ≤
      9.67 * X ^ diagonalExponent + 0.0007 * X ^ diagonalExponent := by
    calc
      _ ≤ ∑ k ∈ K, (sqrt (area k * col k) + (sqrt (area k * row k) + 1.415 * reciprocalScale X k)) :=
        sum_le_sum fun k _ => by linarith only [diagonal_split k]
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hcol hm.1
  have hrewrite (k : Cell) : unfoldedPrice X radius k + foldedPrice X radius k =
      (3.64 + 0.0083 * 4) * (diagonalScale k + 1.415 * reciprocalScale X k) +
        (4.94 + 0.0083 * 16) * positiveScale X radius k +
        (50 * 1.19 * (1 + 5.7 * 0.000061)) *
          sqrt (interactionScale X radius k * reciprocalScale X k) := by
    unfold unfoldedPrice foldedPrice
    ring
  have hsum : (∑ k ∈ K, (unfoldedPrice X radius k + foldedPrice X radius k)) =
      (3.64 + 0.0083 * 4) * (∑ k ∈ K, (diagonalScale k + 1.415 * reciprocalScale X k)) +
        (4.94 + 0.0083 * 16) * (∑ k ∈ K, positiveScale X radius k) +
        (50 * 1.19 * (1 + 5.7 * 0.000061)) *
          (∑ k ∈ K, sqrt (interactionScale X radius k * reciprocalScale X k)) := by
    simp only [hrewrite, mul_add, sum_add_distrib, mul_sum]
  rw [hsum]
  nlinarith only [hB, hC, hm.2, rpow_nonneg xp.le diagonalExponent,
    rpow_nonneg xp.le positiveExponent]

/-- The axis is an exact multiple of sixteen once the short dyadic base
reaches the range where folds are used. -/
theorem large_dyadic_multiple_sixteen {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    {j : ℕ} (h : X ^ (0.02 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ)) : 16 ∣ 2 ^ j := by
  have hl : (16 : ℝ) < X ^ (0.02 : ℝ) := by
    rw [rpow_def_of_pos xp]
    have he := add_one_le_exp (log X * 0.02)
    linarith only [he, hL]
  have hj : 4 ≤ j := by
    by_contra! hno
    have hn : (2 ^ j : ℕ) ≤ 16 := (Nat.pow_le_pow_right (by decide : 0 < 2) hno.le).trans_eq (by decide)
    have hh : ((2 ^ j : ℕ) : ℝ) ≤ 16 := by exact_mod_cast hn
    exact hl.not_ge (h.trans hh)
  exact (by norm_num : 16 ∣ 2 ^ (4 : ℕ)).trans (pow_dvd_pow 2 hj)

/-- Crossed boxes with a very short axis can be paid directly from the
number of pairs. Their short axis must be the column. -/
theorem tiny_crossed_area_sum {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    {K : Finset Cell} (g : Footprint X K)
    (hcross : ∀ k ∈ K, X ^ physicalAlpha / 2 ≤ row k)
    (hsmall : ∀ k ∈ K, min (row k) (col k) < X ^ (0.02 : ℝ)) :
    (∑ k ∈ K, 2 * area k) ≤ 2 * 0.38 * 0.70 * (log X) ^ 2 * X ^ (0.282 : ℝ) := by
  have hx := one_le_X xp hL
  have hcmp : X ^ (0.02 : ℝ) ≤ X ^ physicalAlpha / 2 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [mul_comm, ← le_div_iff₀ (rpow_pos_of_pos xp _), ← rpow_sub xp, rpow_def_of_pos xp]
    have ht := add_one_le_exp (log X * (physicalAlpha - 0.02))
    apply le_trans _ ht
    norm_num
    linarith only [hL]
  have hcol k (hk : k ∈ K) : col k ≤ X ^ (0.02 : ℝ) := by
    have hnot : ¬row k ≤ col k := by
      intro h
      have hh := hsmall k hk
      rw [min_eq_left h] at hh
      exact (hcmp.trans (hcross k hk)).not_gt hh
    have hh := hsmall k hk
    rw [min_eq_right (lt_of_not_ge hnot).le] at hh
    exact hh.le
  have hpoint k (hk : k ∈ K) : area k ≤ X ^ (0.282 : ℝ) := by
    rw [area_eq]
    refine (mul_le_mul (g.rowCap k hk) (hcol k hk) (by unfold col; positivity) (by positivity)).trans ?_
    rw [← rpow_add xp]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc
    _ ≤ ∑ _k ∈ K, 2 * X ^ (0.282 : ℝ) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hpoint k hk) (by norm_num)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right (grid_size xp hL g).1
        (by positivity : 0 ≤ 2 * X ^ (0.282 : ℝ))
      exact h.trans_eq (by ring)

end

end OppermannP2.ScoreSieveDyadicBudget
