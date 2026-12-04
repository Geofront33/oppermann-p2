import LegendreP2.CompletePrimeSieve
import Mathlib.NumberTheory.Chebyshev

namespace OppermannP2.ExplicitChebyshevSmall

open Real Chebyshev

set_option exponentiation.threshold 200000

private abbrev q : ℕ := 10000000000
private abbrev lnLo : ℕ := 6931471803
private abbrev lnHi : ℕ := 6931471808
private abbrev tDen : ℕ := 64 * q
private abbrev lDen : ℕ := 1024 * q

/-- A row gives the bounding powers of two and both signed error budgets. -/
private def checkRow (n p k h : ℕ) : Bool := decide (
  2 ^ k ≤ p ^ 64 ∧ p ^ 64 < 2 ^ (k + 1) ∧ (n + 1) ^ 1024 < 2 ^ h ∧
  10 * (tDen * (n + 1) - lnLo * k) * (lnHi * h) ^ 4 ≤ 1513 * (tDen * (n + 1)) * lDen ^ 4 ∧
  10 * (lnHi * (k + 1) - tDen * n) * (lnHi * h) ^ 4 ≤ 1513 * (tDen * n) * lDen ^ 4)

private def bump (p n : ℕ) : ℕ := if LegendreP2.CompletePrimes.smallPrime n then p * n else p

private theorem primorial_step (n : ℕ) : bump (primorial n) (n + 1) = primorial (n + 1) := by
  rw [primorial_add n 1]
  simp [bump, LegendreP2.CompletePrimes.smallPrime_spec, Nat.Ico_succ_singleton, Finset.prod_filter]

private def replay (n p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, h) :: rows => checkRow n p k h && replay (n + 1) (bump p (n + 1)) rows

private theorem replay_sound {rows : List (ℕ × ℕ)} {n j : ℕ}
    (ok : replay n (primorial n) rows = true) (hj : j < rows.length) :
    ∃ k h, checkRow (n + j) (primorial (n + j)) k h = true := by
  induction rows generalizing n j with
  | nil => simp at hj
  | cons row tail ih =>
    obtain ⟨k, h⟩ := row
    obtain ⟨head, ht⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => exact ⟨k, h, by simpa only [Nat.add_zero] using head⟩
    | succ j =>
      rw [primorial_step] at ht
      simpa only [Nat.add_right_comm n 1 j, Nat.succ_eq_add_one, Nat.add_assoc] using
        ih ht (Nat.lt_of_succ_lt_succ hj)

set_option compiler.relaxedMetaCheck true

open Lean Elab Term in
elab "chebyshevSmallRows%" : term => do
  let mut p := 1
  let mut rows : Array (ℕ × ℕ) := #[]
  for n in [2:1427] do
    p := bump p n
    rows := rows.push ((p ^ 64).log2, ((n + 1) ^ 1024).log2 + 1)
  return toExpr rows.toList

private def rows : List (ℕ × ℕ) := chebyshevSmallRows%

private theorem rows_length : rows.length = 1425 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked : replay 2 (primorial 2) rows = true := by decide +kernel

private theorem cell {n : ℕ} (lo : 2 ≤ n) (hi : n < 1427) :
    ∃ k h, checkRow n (primorial n) k h = true := by
  have j : n - 2 < rows.length := by rw [rows_length]; omega
  simpa only [Nat.add_sub_of_le lo] using replay_sound checked j

private theorem difference_le_nat_sub (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega))

private theorem log_dyadic_lower {p k d : ℕ} (_hp : 0 < p) (bound : 2 ^ k ≤ p ^ d) :
    (k : ℝ) * log 2 ≤ (d : ℝ) * log p := by
  have realBound : (2 : ℝ) ^ k ≤ (p : ℝ) ^ d := by exact_mod_cast bound
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) realBound

private theorem log_dyadic_upper {p k d : ℕ} (hp : 0 < p) (bound : p ^ d ≤ 2 ^ k) :
    (d : ℝ) * log p ≤ (k : ℝ) * log 2 := by
  have realBound : (p : ℝ) ^ d ≤ (2 : ℝ) ^ k := by exact_mod_cast bound
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) realBound

private theorem lo_ln : (lnLo : ℝ) / q ≤ log 2 := by
  have b := Real.log_two_gt_d9.le
  norm_num [lnLo, q] at b ⊢
  exact b

private theorem hi_ln : log 2 ≤ (lnHi : ℝ) / q := by
  have b := Real.log_two_lt_d9.le
  norm_num [lnHi, q] at b ⊢
  exact b

private theorem theta_lower {x : ℝ} {k : ℕ} (h : 2 ^ k ≤ (primorial ⌊x⌋₊) ^ 64) :
    (lnLo : ℝ) * k / tDen ≤ theta x := by
  have lg := log_dyadic_lower (primorial_pos _) h
  have scale := mul_le_mul_of_nonneg_left lo_ln (Nat.cast_nonneg (α := ℝ) k)
  rw [theta_eq_log_primorial]
  norm_num [tDen, lnLo, q] at lg scale ⊢
  linarith only [lg, scale]

private theorem theta_upper {x : ℝ} {k : ℕ} (h : (primorial ⌊x⌋₊) ^ 64 < 2 ^ (k + 1)) :
    theta x ≤ (lnHi : ℝ) * (k + 1) / tDen := by
  have lg := log_dyadic_upper (primorial_pos _) h.le
  have scale := mul_le_mul_of_nonneg_left hi_ln (Nat.cast_nonneg (α := ℝ) (k + 1))
  rw [theta_eq_log_primorial]
  norm_num [tDen, lnHi, q] at lg scale ⊢
  linarith only [lg, scale]

private theorem log_upper {x : ℝ} {n h : ℕ} (hx : 0 < x) (below : x ≤ ((n + 1 : ℕ) : ℝ))
    (bound : (n + 1) ^ 1024 < 2 ^ h) : log x ≤ (lnHi : ℝ) * h / lDen := by
  have lg := log_dyadic_upper (Nat.succ_pos _) bound.le
  have le := Real.log_le_log hx below
  have scale := mul_le_mul_of_nonneg_left hi_ln (Nat.cast_nonneg (α := ℝ) h)
  norm_num [lDen, lnHi, q] at lg le scale ⊢
  linarith only [lg, le, scale]

private theorem budget {a d z : ℕ} (hd : 0 < d)
    (bound : 10 * a * z ^ 4 ≤ 1513 * d * lDen ^ 4) :
    (a : ℝ) / d * ((z : ℝ) / lDen) ^ 4 ≤ 151.3 := by
  have den : 0 < (d : ℝ) * (lDen : ℝ) ^ 4 := by positivity
  have scaled : 10 * (a : ℝ) * (z : ℝ) ^ 4 ≤ 1513 * (d : ℝ) * (lDen : ℝ) ^ 4 := by exact_mod_cast bound
  rw [div_pow, div_mul_div_comm]
  apply (div_le_iff₀ den).mpr
  apply (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 10)).mp
  calc
    _ = 10 * (a : ℝ) * (z : ℝ) ^ 4 := by ring
    _ ≤ 1513 * (d : ℝ) * (lDen : ℝ) ^ 4 := scaled
    _ = _ := by ring

set_option maxRecDepth 8192 in
/-- Dusart's quartic error bound on the compact interval below 1427. -/
theorem theta4_small {x : ℝ} (hx : 2 ≤ x) (hxUpper : x < 1427) :
    |theta x - x| ≤ 151.3 * x / (log x) ^ 4 := by
  let n := ⌊x⌋₊
  have x0 : 0 < x := by linarith only [hx]
  have nLo : 2 ≤ n := (Nat.le_floor_iff x0.le).mpr (by exact_mod_cast hx)
  have nHi : n < 1427 := (Nat.floor_lt x0.le).mpr (by exact_mod_cast hxUpper)
  have natLo : (n : ℝ) ≤ x := Nat.floor_le x0.le
  have natHi : x ≤ ((n + 1 : ℕ) : ℝ) := by
    exact (by simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x : x < ((n + 1 : ℕ) : ℝ)).le
  have nPos : 0 < n := (by decide : 0 < (2 : ℕ)).trans_le nLo
  have n0 : 0 < (n : ℝ) := by exact_mod_cast nPos
  have np : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨k, h, row⟩ := cell nLo nHi
  unfold checkRow at row
  obtain ⟨pLo, pHi, lp, budgetLo, budgetHi⟩ := of_decide_eq_true row
  have tLo := theta_lower (x := x) pLo
  have tHi := theta_upper (x := x) pHi
  have t0 : 0 ≤ theta x := theta_nonneg x
  let a := tDen * (n + 1)
  let b := tDen * n
  let eLo : ℝ := ((a - lnLo * k : ℕ) : ℝ) / a
  let eHi : ℝ := ((lnHi * (k + 1) - b : ℕ) : ℝ) / b
  let L : ℝ := ((lnHi * h : ℕ) : ℝ) / lDen
  let E := max eLo eHi
  have lowComparison : (lnLo : ℝ) * k / tDen / ((n + 1 : ℕ) : ℝ) ≤ theta x / x :=
    (div_le_div_of_nonneg_right tLo np.le).trans (div_le_div_of_nonneg_left t0 x0 natHi)
  have highComparison : theta x / x ≤ (lnHi : ℝ) * (k + 1) / tDen / n :=
    (div_le_div_of_nonneg_left t0 n0 natLo).trans (div_le_div_of_nonneg_right tHi n0.le)
  have eLower : 1 - theta x / x ≤ eLo := calc
    _ ≤ 1 - (lnLo : ℝ) * k / tDen / ((n + 1 : ℕ) : ℝ) := sub_le_sub_left lowComparison 1
    _ = ((a : ℝ) - ((lnLo * k : ℕ) : ℝ)) / a := by
      dsimp [a]
      push_cast
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (difference_le_nat_sub _ _) (by positivity)
  have eUpper : theta x / x - 1 ≤ eHi := calc
    _ ≤ (lnHi : ℝ) * (k + 1) / tDen / n - 1 := sub_le_sub_right highComparison 1
    _ = (((lnHi * (k + 1) : ℕ) : ℝ) - (b : ℝ)) / b := by
      dsimp [b]
      push_cast
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (difference_le_nat_sub _ _) (by positivity)
  have rel : |theta x / x - 1| ≤ E := by
    apply abs_le.mpr
    refine ⟨?_, eUpper.trans (le_max_right ..)⟩
    linarith only [eLower.trans (le_max_left eLo eHi)]
  have e0 : 0 ≤ E := (by positivity : 0 ≤ eLo).trans (le_max_left ..)
  have lg0 : 0 < log x := Real.log_pos (by linarith only [hx])
  have lgComparison : log x ≤ L := by
    simpa only [L, Nat.cast_mul] using log_upper x0 natHi lp
  have L0 := lg0.trans_le lgComparison
  have scale : E * L ^ 4 ≤ (151.3 : ℝ) := by
    rw [show E = max eLo eHi from rfl, max_mul_of_nonneg _ _ (pow_nonneg L0.le 4)]
    have lower := budget (a := a - lnLo * k) (d := a) (z := lnHi * h)
      (Nat.mul_pos (by decide) (Nat.succ_pos _)) budgetLo
    have upper := budget (a := lnHi * (k + 1) - b) (d := b) (z := lnHi * h)
      (Nat.mul_pos (by decide) nPos) budgetHi
    exact max_le lower upper
  have signed : |theta x / x - 1| * (log x) ^ 4 ≤ 151.3 := by
    exact (mul_le_mul rel (pow_le_pow_left₀ lg0.le lgComparison 4) (by positivity) e0).trans scale
  have product : x * (theta x / x - 1) = theta x - x := by field_simp [x0.ne']
  calc
    |theta x - x| = |x * (theta x / x - 1)| := congrArg abs product.symm
    _ = x * |theta x / x - 1| := by rw [abs_mul, abs_of_pos x0]
    _ ≤ x * (151.3 / (log x) ^ 4) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos lg0 4)).mpr signed) x0.le
    _ = _ := by ring

#print axioms theta4_small

end OppermannP2.ExplicitChebyshevSmall
