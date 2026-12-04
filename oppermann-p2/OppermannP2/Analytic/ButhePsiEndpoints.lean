import OppermannP2.Analytic.ExplicitChebyshevButheChunk

namespace OppermannP2.ButheTransfer

open Real Chebyshev
open OppermannP2.ExplicitChebyshevButhe
open private log_dyadic_lower log_dyadic_upper from OppermannP2.Analytic.ExplicitChebyshevSmall
open private gridOfReplay gridChecked from OppermannP2.Analytic.ExplicitChebyshevButheGrid

/-- The Chebyshev ψ function is constant between consecutive prime powers. -/
theorem psi_eq_of_no_prime_power {m p : ℕ} {x : ℝ}
    (xl : (m : ℝ) ≤ x) (xu : x < p)
    (gap : ∀ t, m < t → t < p → ¬ IsPrimePow t) :
    psi x = psi m := by
  have x0 : 0 ≤ x := (Nat.cast_nonneg m).trans xl
  have ml : m ≤ ⌊x⌋₊ := (Nat.le_floor_iff x0).mpr xl
  have pu : ⌊x⌋₊ < p := (Nat.floor_lt x0).mpr xu
  rw [psi, psi, Nat.floor_natCast]
  symm
  apply Finset.sum_subset
  · intro t ht
    obtain ⟨tpos, tlo⟩ := Finset.mem_Ioc.mp ht
    exact Finset.mem_Ioc.mpr ⟨tpos, tlo.trans ml⟩
  · intro t ht hnot
    obtain ⟨tpos, thi⟩ := Finset.mem_Ioc.mp ht
    have low : m < t := by
      by_contra! le
      exact hnot (Finset.mem_Ioc.mpr ⟨tpos, le⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (gap t low (thi.trans_lt pu))

/-- Two one-sided endpoint checks suffice on any interval without an interior prime power. -/
theorem psi_bound_of_endpoints {m p : ℕ} {x c : ℝ}
    (m1 : 1 ≤ m) (c0 : 0 ≤ c) (c2 : c ≤ 2)
    (xl : (m : ℝ) ≤ x) (xu : x < p)
    (gap : ∀ t, m < t → t < p → ¬ IsPrimePow t)
    (left : psi m - (m : ℝ) ≤ c * sqrt m)
    (right : (p : ℝ) - psi m ≤ c * sqrt p) :
    |x - psi x| ≤ c * sqrt x := by
  have x1 : 1 ≤ x := (by exact_mod_cast m1 : (1 : ℝ) ≤ m).trans xl
  rw [psi_eq_of_no_prime_power xl xu gap, abs_le]
  constructor
  · have mono := mul_le_mul_of_nonneg_left (sqrt_le_sqrt xl) c0
    linarith only [mono, left, xl]
  · have mono := sub_sqrt_mono c2 x1 xu.le
    linarith only [mono, right]

/-- Rational corrections tighten the dyadic grid bracket within a bin. -/
theorem grid_log_interpolation {b e j : ℕ} (bp : 0 < b) (he : e ≤ 24)
    (hj : j < gridPrecision) (ha : 1 < gridAt j) :
    let a := gridAt j
    let u := normalized b e
    let center : ℝ := ((e * gridPrecision + j : ℕ) : ℝ) * log 2 / gridPrecision
    center + ((u : ℝ) - a) / u ≤ log b ∧
      log b ≤ center + ((u : ℝ) - ((a - 1 : ℕ) : ℝ)) / ((a - 1 : ℕ) : ℝ) := by
  dsimp only
  set a := gridAt j with a_eq
  set u := normalized b e with u_eq
  set center : ℝ := ((e * gridPrecision + j : ℕ) : ℝ) * log 2 / gridPrecision with center_eq
  have a0 : 0 < a := (by decide : 0 < 1).trans ha
  have a1 : 0 < a - 1 := Nat.sub_pos_of_lt ha
  have ua : (0 : ℝ) < u := by
    rw [u_eq, normalized, Nat.cast_mul]
    positivity
  have ba : (0 : ℝ) < b := by exact_mod_cast bp
  have aa : (0 : ℝ) < a := by exact_mod_cast a0
  have ab : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast a1
  have raw := gridOfReplay hj.le gridChecked
  have dyadicLo := log_dyadic_lower a0 raw.2
  have dyadicHi := log_dyadic_upper a1 raw.1.le
  have pad : 24 * gridPrecision + j = (e * gridPrecision + j) + (24 - e) * gridPrecision := by
    calc
      _ = (e + (24 - e)) * gridPrecision + j :=
        congrArg (fun t => t * gridPrecision + j) (Nat.add_sub_of_le he).symm
      _ = _ := by rw [Nat.add_mul]; omega
  have rearrange : ((24 * gridPrecision + j : ℕ) : ℝ) * log 2 =
      (gridPrecision : ℝ) * (center + ((24 - e : ℕ) : ℝ) * log 2) := by
    rw [pad, center_eq]
    push_cast
    norm_num [gridPrecision]
    ring
  have centerLo : center + ((24 - e : ℕ) : ℝ) * log 2 ≤ log a := by
    rw [rearrange] at dyadicLo
    norm_num [gridPrecision] at dyadicLo
    linarith only [dyadicLo]
  have centerHi : log ((a - 1 : ℕ) : ℝ) ≤ center + ((24 - e : ℕ) : ℝ) * log 2 := by
    rw [rearrange] at dyadicHi
    norm_num [gridPrecision] at dyadicHi
    linarith only [dyadicHi]
  have shift : log (u : ℝ) = log b + ((24 - e : ℕ) : ℝ) * log 2 := by
    rw [u_eq, normalized, Nat.cast_mul, Nat.cast_pow,
      log_mul ba.ne' (by positivity), log_pow]
    norm_num
  have ratioLo : ((u : ℝ) - a) / u ≤ log (u : ℝ) - log a := by
    have h := one_sub_inv_le_log_of_pos (div_pos ua aa)
    rw [log_div ua.ne' aa.ne', inv_div] at h
    rwa [sub_div, div_self ua.ne']
  have ratioHi : log (u : ℝ) - log ((a - 1 : ℕ) : ℝ) ≤
      ((u : ℝ) - ((a - 1 : ℕ) : ℝ)) / ((a - 1 : ℕ) : ℝ) := by
    have h := log_le_sub_one_of_pos (div_pos ua ab)
    rw [log_div ua.ne' ab.ne'] at h
    rwa [sub_div, div_self ab.ne']
  exact ⟨by linarith only [shift, centerLo, ratioLo], by linarith only [shift, centerHi, ratioHi]⟩

#print axioms psi_bound_of_endpoints
#print axioms grid_log_interpolation

end OppermannP2.ButheTransfer
