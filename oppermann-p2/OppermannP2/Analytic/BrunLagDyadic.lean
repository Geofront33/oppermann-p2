import OppermannP2.Analytic.BrunLagFactors

/-! Rational certificates for replacing the original dyadic prime-axis factors. -/

namespace OppermannP2.BrunLag

open Finset
open scoped BigOperators

private theorem alpha_nonneg (d : ℕ) : (0 : ℝ) ≤ (alpha d : ℝ) := by
  exact_mod_cast (show 0 ≤ alpha d from by
    unfold alpha
    split
    · exact le_min (by positivity) (by positivity)
    · positivity)

private theorem alpha_density {d : ℕ} (hd : 0 < d) :
    PrimeIntervalDensity (2^d) (alpha d : ℝ) := by
  unfold alpha
  split_ifs with hs
  · rw [Rat.cast_min, min_def]
    split_ifs
    · push_cast
      exact primeIntervalDensity_dyadic hd
    · push_cast
      exact primeIntervalDensity_small_dyadic ⟨d,hs⟩
  · push_cast
    exact primeIntervalDensity_dyadic hd

/-- The direction and minimum height of the prime neighbours of the base prime. -/
def LargePrimeLags (q R : ℕ) (a : Finset ℕ) : Prop :=
  (∀ v ∈ a, (q+v).Prime ∧ R < q+v) ∨
  (R < q ∧ ∀ v ∈ a, (q-v).Prime ∧ R < q-v)

private theorem lag_axis_of_large {q R D : ℕ} {a : Finset ℕ}
    (axis : LargePrimeLags q R a) (hD : D^2 ≤ R) : PrimeLagAxis D q R a := by
  rcases axis with axis | ⟨hqR, axis⟩
  · exact Or.inl (fun v hv ↦ ⟨(axis v hv).1, lt_of_le_of_lt hD (axis v hv).2⟩)
  · exact Or.inr ⟨hqR, fun v hv ↦ ⟨(axis v hv).1, lt_of_le_of_lt hD (axis v hv).2⟩⟩

private theorem even_large_prime_lags {q R : ℕ} {a : Finset ℕ}
    (hq : q.Prime) (hq₂ : q ≠ 2) (hR : 2 ≤ R)
    (axis : LargePrimeLags q R a) : ∀ k ∈ a, Even k := by
  intro k hk
  have oq := hq.odd_of_ne_two hq₂
  rcases axis with ha | ⟨_, ha⟩
  · obtain ⟨hp, hlarge⟩ := ha k hk
    have op := hp.odd_of_ne_two (by omega)
    have he := (Nat.even_sub' (show q ≤ q+k by omega)).mpr
      (show Odd (q+k) ↔ Odd q from ⟨fun _ ↦ oq, fun _ ↦ op⟩)
    simpa using he
  · obtain ⟨hp, hlarge⟩ := ha k hk
    have op := hp.odd_of_ne_two (by omega)
    have he := (Nat.even_sub' (show q-k ≤ q by omega)).mpr
      (show Odd q ↔ Odd (q-k) from ⟨fun _ ↦ op, fun _ ↦ oq⟩)
    have hkq : k ≤ q := by omega
    rwa [Nat.sub_sub_self hkq] at he

private theorem even_radius {b : ℕ} (hb : 1 ≤ b) :
    2^b = 2 * 2^(b-1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hb]
  rw [pow_succ, mul_comm]

private theorem pow_support_le {b d : ℕ} (hd : 2*d ≤ b) :
    ((2:ℕ)^d)^2 ≤ 2^b := by
  rw [← pow_mul, Nat.mul_comm]
  exact pow_le_pow_right₀ (by decide) hd

set_option maxHeartbeats 800000 in
/-- Positive dyadic prime-axis lag bound using only the Selberg interval theorem. -/
theorem positive_dyadic_prime_lags_le {b q : ℕ} {a : Finset ℕ}
    (hb : 1 ≤ b) (hmax : b ≤ 4096)
    (hq : q.Prime) (hq₂ : q ≠ 2) (ha : a ⊆ Icc 1 (2^b)) (axis : LargePrimeLags q (2^b) a) :
    ∑ k ∈ a, positiveWeight ((2^b : ℕ) : ℝ) k ≤
      (positiveFactor b : ℝ) * ((2^b : ℕ) : ℝ) := by
  let d := positiveSupportPower b
  let R := (2^b : ℕ)
  have hr : 0 < R := by dsimp [R]; positivity
  have hre : 2 ≤ R := by
    dsimp [R]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hb
  change (∑ k ∈ a, positiveWeight R k) ≤ (positiveFactor b : ℝ) * R
  unfold positiveFactor
  change _ ≤ ((if d = 0 then (2/15 : ℚ) else (4/15)*alpha d + (385/1000)/(2^(b-2*d)) : ℚ) : ℝ) * R
  split_ifs with hd
  · change a ⊆ Icc 1 R at ha
    have hh : R = 2 * 2^(b-1) := even_radius hb
    have he := even_large_prime_lags hq hq₂ hre axis
    rw [hh] at ha ⊢
    have h := positive_even_lags_le (N := (2:ℕ)^(b-1)) (by positivity) ha he
    simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] using h
  · have de : 2*d ≤ b := (comparison_at hb hmax).1
    have ha' := positive_prime_lags_le hr ha (lag_axis_of_large axis (pow_support_le de))
      (alpha_nonneg d) (alpha_density (Nat.pos_of_ne_zero hd))
    convert ha' using 1
    dsimp only [R]
    push_cast
    change (((4/15:ℝ) * (alpha d:ℝ) + (385/1000) / (2:ℝ)^(b-2*d)) * (2:ℝ)^b) =
      (alpha d : ℝ) * ((4/15) * (2:ℝ)^b) + ((2:ℝ)^d)^2 * (385/1000)
    rw [show (2:ℝ)^b = (2:ℝ)^(b-2*d) * ((2:ℝ)^d)^2 by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega]
    field_simp

private theorem pow_half_le_sqrt_pow (b : ℕ) :
    (2:ℝ)^(b/2) ≤ Real.sqrt ((2:ℝ)^b) := by
  refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

set_option maxHeartbeats 800000 in
/-- Negative dyadic prime-axis lag bound with split at `D²`. -/
theorem negative_dyadic_prime_lags_le {b q : ℕ} {a : Finset ℕ}
    (hb : 1 ≤ b) (hmax : b ≤ 4096)
    (hq : q.Prime) (hq₂ : q ≠ 2) (ha : a ⊆ Icc 1 (2^b)) (axis : LargePrimeLags q (2^b) a) :
    ∑ k ∈ a, negativeWeight ((2^b : ℕ) : ℝ) k ≤
      (negativeFactor b : ℝ) * Real.sqrt ((2^b : ℕ) : ℝ) := by
  let d := negativeSupportPower b
  let R := (2^b : ℕ)
  have hre : 2 ≤ R := by
    dsimp [R]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hb
  change (∑ k ∈ a, negativeWeight R k) ≤ (negativeFactor b : ℝ) * Real.sqrt R
  unfold negativeFactor
  change _ ≤ ((if d = 0 then (2/3 : ℚ) else (4/3)*alpha d + 2/(2^(b/2-d)) : ℚ) : ℝ) *
    Real.sqrt R
  split_ifs with hd
  · change a ⊆ Icc 1 R at ha
    have hh : R = 2 * 2^(b-1) := even_radius hb
    have he := even_large_prime_lags hq hq₂ hre axis
    rw [hh] at ha ⊢
    have h := negative_even_lags_le (N := (2:ℕ)^(b-1)) (by positivity) ha he
    simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] using h
  · have de : 2*d ≤ b := (comparison_at hb hmax).2.1
    have dpos := Nat.pos_of_ne_zero hd
    have Dlarge : 2 ≤ (2:ℕ)^d := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) dpos
    have h := negative_prime_lags_square_le Dlarge (pow_support_le de) ha hq hq₂
      (lag_axis_of_large axis (pow_support_le de)) (alpha_nonneg d) (alpha_density dpos)
    refine h.trans ?_
    dsimp only [R]
    push_cast
    have hscale : (2:ℝ)^d ≤ Real.sqrt ((2:ℝ)^b) / (2:ℝ)^(b/2-d) := by
      rw [le_div_iff₀ (by positivity), ← pow_add, Nat.add_sub_of_le (by omega : d ≤ b/2)]
      exact pow_half_le_sqrt_pow b
    norm_cast at h
    change (4/3:ℝ) * (alpha d : ℝ) * Real.sqrt ((2:ℝ)^b) + 2 * (2:ℝ)^d ≤
      ((4/3) * (alpha d:ℝ) + 2 / (2:ℝ)^(b/2-d)) * Real.sqrt ((2:ℝ)^b)
    calc
      _ ≤ (4/3:ℝ) * (alpha d : ℝ) * Real.sqrt ((2:ℝ)^b) +
            2 * (Real.sqrt ((2:ℝ)^b) / (2:ℝ)^(b/2-d)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 2)) _
      _ = _ := by ring

/-- The checked replacement positive factor is at most the existing coefficient. -/
theorem positiveFactor_le_original {b : ℕ} (hb : 1 ≤ b) (hmax : b ≤ 4096) :
    positiveFactor b ≤ originalPositive b :=
  (comparison_at hb hmax).2.2.1

/-- The replacement negative factor is no larger than the existing real
coefficient. The lower certificate rounds its fractional power downward. -/
theorem negativeFactor_le_original {b : ℕ} (hb : 1 ≤ b) (hmax : b ≤ 4096) :
    (negativeFactor b : ℝ) ≤ min (4/3) ((2:ℝ)^(-(b:ℝ)/8) + 1600/(207*(b:ℝ))) := by
  have h : (negativeFactor b : ℝ) ≤ (originalNegativeLower b : ℝ) := by
    exact_mod_cast (comparison_at hb hmax).2.2.2
  refine h.trans ?_
  unfold originalNegativeLower
  push_cast
  gcongr
  have exp_le : -(((b+7)/8 : ℕ) : ℝ) ≤ -(b:ℝ)/8 := by
    have hn : b ≤ 8*((b+7)/8) := by omega
    have hr : (b:ℝ) ≤ 8 * (((b+7)/8 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  rw [one_div, ← Real.rpow_natCast (2:ℝ) ((b+7)/8), ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) exp_le

/-- In a dyadic prime box starting at `2^P`, every prime is strictly above
the shift length `2^b` whenever `P ≥ 2` and `b ≤ P`. -/
theorem prime_above_shift_of_dyadic_box {P b r : ℕ} (hP : 2 ≤ P) (hb : b ≤ P)
    (hr : r.Prime) (hlow : 2^P ≤ r) : 2^b < r := by
  have hp : 2^b ≤ (2:ℕ)^P := pow_le_pow_right₀ (by decide) hb
  apply lt_of_le_of_lt hp (lt_of_le_of_ne hlow ?_)
  intro heq
  have heven : Even r := by
    rw [← heq, even_radius (by omega : 1 ≤ P)]
    exact ⟨(2:ℕ)^(P-1), by omega⟩
  have r2 := hr.even_iff.mp heven
  have p4 : 4 ≤ (2:ℕ)^P := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hP
  omega

/-- Both archived prime-axis coefficients are valid using the proved
Selberg estimate in place of Brun--Titchmarsh. -/
theorem dyadic_prime_lags_original_factors {b q : ℕ} {a : Finset ℕ}
    (hb : 1 ≤ b) (hmax : b ≤ 4096)
    (hq : q.Prime) (hq₂ : q ≠ 2) (ha : a ⊆ Icc 1 (2^b)) (axis : LargePrimeLags q (2^b) a) :
    (∑ k ∈ a, positiveWeight ((2^b : ℕ) : ℝ) k) ≤
      (originalPositive b : ℝ) * ((2^b : ℕ) : ℝ) ∧
    (∑ k ∈ a, negativeWeight ((2^b : ℕ) : ℝ) k) ≤
      min (4/3) ((2:ℝ)^(-(b:ℝ)/8) + 1600/(207*(b:ℝ))) * Real.sqrt ((2^b : ℕ) : ℝ) := by
  exact ⟨(positive_dyadic_prime_lags_le hb hmax hq hq₂ ha axis).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast positiveFactor_le_original hb hmax)
        (by positivity)),
    (negative_dyadic_prime_lags_le hb hmax hq hq₂ ha axis).trans
      (mul_le_mul_of_nonneg_right (negativeFactor_le_original hb hmax) (by positivity))⟩

end OppermannP2.BrunLag
