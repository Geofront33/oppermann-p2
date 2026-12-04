import OppermannP2.Analytic.ExplicitChebyshevSmall
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.ExplicitChebyshevButhe

open Real Chebyshev
open private theta_lower theta_upper lnLo lnHi tDen q from OppermannP2.Analytic.ExplicitChebyshevSmall
open private checkRow rows rows_length checked replay primorial_step bump from OppermannP2.Analytic.ExplicitChebyshevSmall

private def smallPrimorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => bump (smallPrimorial n) (n + 1)

private theorem smallPrimorial_eq (n : ℕ) : smallPrimorial n = primorial n := by
  induction n with
  | zero => simp [smallPrimorial]
  | succ n ih =>
    rw [smallPrimorial, ih, primorial_step]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 200000 in
private theorem endpoint_powers :
    2 ^ 124909 ≤ (primorial 1423) ^ 64 ∧ (primorial 1426) ^ 64 < 2 ^ 124910 := by
  rw [← smallPrimorial_eq 1423, ← smallPrimorial_eq 1426]
  decide +kernel

private theorem floor1423 : ⌊(1423 : ℝ)⌋₊ = 1423 := by norm_num

private theorem floor14269 : ⌊(14269 / 10 : ℝ)⌋₊ = 1426 := by
  apply (Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 14269 / 10)).mpr
  norm_num

private theorem theta1423_lower : (1352 : ℝ) ≤ theta 1423 := by
  have lower := theta_lower (x := 1423) (k := 124909) (by simpa only [floor1423] using endpoint_powers.1)
  exact (by norm_num [lnLo, tDen, q] : (1352 : ℝ) ≤ (lnLo : ℝ) * (124909 : ℕ) / tDen).trans lower

/-- The four real cells between the two relevant cutoffs obey the bound with constant 2. -/
theorem short_sqrt_upper {x : ℝ} (hx : 1423 ≤ x) (hu : x < 1427) :
    x - theta x ≤ 2 * sqrt x := by
  have thetaBound := theta1423_lower.trans (theta_mono hx)
  have sqrtBound : (37.5 : ℝ) ≤ sqrt x := by
    have hs : (37.5 : ℝ) ^ 2 ≤ x := (by norm_num : (37.5 : ℝ) ^ 2 ≤ 1423).trans hx
    simpa only [sqrt_sq (by norm_num : (0 : ℝ) ≤ 37.5)] using sqrt_le_sqrt hs
  linarith only [thetaBound, hu, sqrtBound]

/-- At this real point the interval starting at 1423 cannot use the constant 1.95. -/
theorem counterexample14269 :
    1.95 * sqrt (14269 / 10 : ℝ) < (14269 / 10 : ℝ) - theta (14269 / 10) := by
  have upper := theta_upper (x := 14269 / 10) (k := 124909)
    (by simpa only [floor14269] using endpoint_powers.2)
  have thetaBound := upper.trans
    (by norm_num [lnHi, tDen, q] : (lnHi : ℝ) * ((124909 : ℕ) + 1) / tDen ≤ (1352.83 : ℝ))
  have sqrtBound : sqrt (14269 / 10 : ℝ) ≤ 37.8 := by
    have hs : (14269 / 10 : ℝ) ≤ (37.8 : ℝ) ^ 2 := by norm_num
    simpa only [sqrt_sq (by norm_num : (0 : ℝ) ≤ 37.8)] using sqrt_le_sqrt hs
  linarith only [thetaBound, sqrtBound]

/-- The exact, cleared-denominator form of the strict lower sign check. -/
abbrev LowerBudget (D n upper : ℕ) : Prop :=
  upper < D * n ∧ (n + 1) * D ^ 2 < 400 * (D * n - upper) ^ 2

/-- Transport the exact lower sign check to any point of the real cell. -/
theorem lower_sign_of_budget {n D upper : ℕ} {x : ℝ} (D0 : 0 < D)
    (lo : (n : ℝ) ≤ x) (hi : x ≤ ((n + 1 : ℕ) : ℝ))
    (thetaBound : theta x ≤ (upper : ℝ) / D) (budget : LowerBudget D n upper) :
    0.05 * sqrt x < x - theta x := by
  let w := D * n - upper
  have dPos : 0 < (D : ℝ) := by exact_mod_cast D0
  have squares : ((n + 1 : ℕ) : ℝ) * (D : ℝ) ^ 2 < 400 * (w : ℝ) ^ 2 := by
    exact_mod_cast budget.2
  have rootLt : sqrt ((n + 1 : ℕ) : ℝ) * D < 20 * (w : ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, sq_sqrt (by positivity)]
    calc
      _ < 400 * (w : ℝ) ^ 2 := squares
      _ = _ := by ring
  have wAsError : (w : ℝ) / D = (n : ℝ) - (upper : ℝ) / D := by
    dsimp [w]
    rw [Nat.cast_sub budget.1.le, Nat.cast_mul]
    field_simp [dPos.ne']
  calc
    0.05 * sqrt x ≤ 0.05 * sqrt ((n + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt hi) (by norm_num)
    _ < (w : ℝ) / D := by
      apply (lt_div_iff₀ dPos).mpr
      linarith only [rootLt]
    _ = (n : ℝ) - (upper : ℝ) / D := wAsError
    _ ≤ _ := sub_le_sub lo thetaBound

private def lowSignCheck (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, _) :: rest => decide (LowerBudget tDen n (lnHi * (k + 1))) && lowSignCheck (n + 1) rest

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem lowSignChecked : lowSignCheck 2 rows = true := by decide +kernel

private theorem checkedSignCell {table : List (ℕ × ℕ)} {n j : ℕ}
    (ok : replay n (primorial n) table = true) (sign : lowSignCheck n table = true)
    (hj : j < table.length) :
    ∃ k h, checkRow (n + j) (primorial (n + j)) k h = true ∧
      LowerBudget tDen (n + j) (lnHi * (k + 1)) := by
  induction table generalizing n j with
  | nil => simp at hj
  | cons row tail ih =>
    obtain ⟨k, h⟩ := row
    obtain ⟨head, ht⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hs, st⟩ := Bool.and_eq_true_iff.mp sign
    cases j with
    | zero => exact ⟨k, h, by simpa only [Nat.add_zero] using head,
        by simpa only [Nat.add_zero] using of_decide_eq_true hs⟩
    | succ j =>
      rw [primorial_step] at ht
      simpa only [Nat.add_right_comm n 1 j, Nat.succ_eq_add_one, Nat.add_assoc] using
        ih ht st (Nat.lt_of_succ_lt_succ hj)

/-- The strict Büthe sign on the interval covered by the primorial replay. -/
theorem lower_sign_small {x : ℝ} (hx : 1 ≤ x) (hu : x < 1427) :
    0.05 * sqrt x < x - theta x := by
  by_cases hSmall : x < 2
  · have floor : ⌊x⌋₊ = 1 := by
      apply (Nat.floor_eq_iff (by linarith only [hx])).mpr
      norm_num
      exact ⟨hx, hSmall⟩
    have thetaZero : theta x = 0 := by rw [theta_eq_log_primorial, floor, primorial_one, Nat.cast_one, log_one]
    have rootLe : sqrt x ≤ 2 := by
      simpa only [sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
        sqrt_le_sqrt (show x ≤ (2 : ℝ) ^ 2 by linarith only [hSmall])
    rw [thetaZero]
    linarith only [rootLe, hx]
  let n := ⌊x⌋₊
  have x0 : 0 ≤ x := by linarith only [hx]
  have n0 : 2 ≤ n := (Nat.le_floor_iff x0).mpr (by exact_mod_cast le_of_not_gt hSmall)
  have nHi : n < 1427 := (Nat.floor_lt x0).mpr (by exact_mod_cast hu)
  have j : n - 2 < rows.length := by rw [rows_length]; omega
  obtain ⟨k, h, row, sign⟩ := checkedSignCell checked lowSignChecked j
  simp only [Nat.add_sub_of_le n0] at row sign
  unfold checkRow at row
  have power := (of_decide_eq_true row).2.1
  have thetaBound : theta x ≤ ((lnHi * (k + 1) : ℕ) : ℝ) / tDen := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using theta_upper (x := x) power
  have nl : (n : ℝ) ≤ x := Nat.floor_le x0
  have nh : x ≤ ((n + 1 : ℕ) : ℝ) := by
    exact (by simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x : x < ((n + 1 : ℕ) : ℝ)).le
  exact lower_sign_of_budget (by decide) nl nh thetaBound sign

#print axioms short_sqrt_upper
#print axioms counterexample14269
#print axioms lower_sign_small

end OppermannP2.ExplicitChebyshevButhe
