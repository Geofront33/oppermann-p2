module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace OppermannP2.ScoreTie

open Set
open scoped BigOperators Nat

noncomputable section

private def beta (k n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ n

private theorem beta_recurrence (k n : ℕ) :
    (k + 1 : ℝ) * beta k (n + 1) = (n + 1 : ℝ) * beta (k + 1) n := by
  let left (t : ℝ) := (k + 1 : ℝ) * (t ^ k * (1 - t) ^ (n + 1))
  let right (t : ℝ) := (n + 1 : ℝ) * (t ^ (k + 1) * (1 - t) ^ n)
  have hl : Continuous left := by dsimp [left]; fun_prop
  have hr : Continuous right := by dsimp [right]; fun_prop
  have hderiv (t : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ (k + 1) * (1 - t) ^ (n + 1)) (left t - right t) t := by
    have ht := (hasDerivAt_id t).pow (k + 1)
    have hs := ((hasDerivAt_id t).const_sub (1 : ℝ)).pow (n + 1)
    convert ht.mul hs using 1
    · rfl
    · simp only [left, right, id, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_succ, mul_one]
      ring
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) ((hl.sub hr).intervalIntegrable (0 : ℝ) 1)
  simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul,
    sub_zero] at hzero
  rw [intervalIntegral.integral_sub (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _)] at hzero
  dsimp only [left, right] at hzero
  simpa only [intervalIntegral.integral_const_mul, beta, sub_eq_zero] using hzero

private theorem beta_factorials (k n : ℕ) :
    beta k n = (k ! : ℝ) * (n ! : ℝ) / ((k + n + 1)! : ℝ) := by
  induction n generalizing k with
  | zero =>
    have hk : (k ! : ℝ) ≠ 0 := by positivity
    simp only [beta, pow_zero, mul_one, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_zero, Nat.add_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
    simp
  | succ n ih =>
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    have hd : (((k + 1) + n + 1)! : ℝ) ≠ 0 := by positivity
    apply (mul_left_cancel₀ hk)
    rw [beta_recurrence, ih]
    rw [show k + (n + 1) + 1 = (k + 1) + n + 1 by omega]
    simp only [Nat.factorial_succ n, Nat.factorial_succ k, Nat.cast_mul, Nat.cast_succ]
    ring

/-- The row-side factor for a bin with `k + 1` selected primes. -/
def rowFactor (k : ℕ) (t : ℝ) : ℝ :=
  (k + 1 : ℝ) * t ^ k * (1 - t)

/-- The column-side factor for a bin with `n + 1` remaining primes. -/
def colFactor (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t) ^ n

theorem continuous_rowFactor (k : ℕ) : Continuous (rowFactor k) := by
  unfold rowFactor
  fun_prop

theorem continuous_colFactor (n : ℕ) : Continuous (colFactor n) := by
  unfold colFactor
  fun_prop

theorem rowFactor_mem_Icc (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rowFactor k t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _)) (sub_nonneg.mpr ht.2), ?_⟩
  have hsum : (∑ i ∈ Finset.range (k + 1), t ^ k) ≤
      ∑ i ∈ Finset.range (k + 1), t ^ i :=
    Finset.sum_le_sum fun i hi =>
      pow_le_pow_of_le_one ht.1 ht.2 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  calc
    rowFactor k t = (∑ i ∈ Finset.range (k + 1), t ^ k) * (1 - t) := by
      simp [rowFactor, Nat.cast_succ]
    _ ≤ (∑ i ∈ Finset.range (k + 1), t ^ i) * (1 - t) :=
      mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr ht.2)
    _ = 1 - t ^ (k + 1) := geom_sum_mul_neg t (k + 1)
    _ ≤ 1 := sub_le_self _ (pow_nonneg ht.1 _)

theorem colFactor_mem_Icc (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    colFactor n t ∈ Icc (0 : ℝ) 1 := by
  exact ⟨pow_nonneg (sub_nonneg.mpr ht.2) _, pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)⟩

/-- The reciprocal binomial coefficient for a split bin admits separated factors
of modulus at most one on a unit interval. The inputs are the two positive
counts, expressed as successors. -/
theorem integral_rowFactor_mul_colFactor (k n : ℕ) :
    (∫ t in (0 : ℝ)..1, rowFactor k t * colFactor n t) =
      (Nat.choose ((k + 1) + (n + 1)) (k + 1) : ℝ)⁻¹ := by
  have hfun : (fun t : ℝ => rowFactor k t * colFactor n t) =
      fun t => (k + 1 : ℝ) * (t ^ k * (1 - t) ^ (n + 1)) := by
    funext t
    simp only [rowFactor, colFactor, pow_succ]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, ← beta, beta_factorials]
  rw [show k + (n + 1) + 1 = (k + 1) + (n + 1) by omega]
  have hc := congrArg (fun a : ℕ => (a : ℝ))
    (Nat.add_choose_mul_factorial_mul_factorial (n + 1) (k + 1))
  push_cast at hc
  rw [Nat.add_comm (n + 1) (k + 1)] at hc
  rw [← hc, Nat.factorial_succ k, Nat.cast_mul, Nat.cast_succ]
  have hchoose : (Nat.choose ((k + 1) + (n + 1)) (k + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right _ _)))
  field_simp [hchoose, Nat.factorial_ne_zero]

/-- Each choice specifies the union of the row positions in a tied bin.
The remaining entries are determined by taking its complement in the bin. -/
theorem sum_over_split_bin {α : Type*} (bin : Finset α) {k n : ℕ}
    (hcard : bin.card = (k + 1) + (n + 1)) :
    (∑ _s ∈ bin.powersetCard (k + 1),
      ∫ t in (0 : ℝ)..1, rowFactor k t * colFactor n t) = 1 := by
  rw [integral_rowFactor_mul_colFactor]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hcard]
  apply mul_inv_cancel₀
  exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right _ _)))

end

end OppermannP2.ScoreTie
