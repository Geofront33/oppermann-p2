import OppermannP2.Analytic.BrunLagWeights
import OppermannP2.Analytic.BrunSelberg.Interval
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The Selberg short-interval bound applied to the two prime lag weights. -/

namespace OppermannP2.BrunLag

open Finset
open scoped BigOperators

/-- The coefficient of the length in a uniform prime count with Selberg
weight support at most `D`. -/
def PrimeIntervalDensity (D : ℕ) (α : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b →
    (((Ioc a b).filter fun p ↦ p.Prime ∧ D ^ 2 < p).card : ℝ) ≤
      α * ((b : ℝ) - a) + (D : ℝ) ^ 2

theorem primeIntervalDensity_log {D : ℕ} (hD : 1 ≤ D) :
    PrimeIntervalDensity D (Real.log ((D : ℝ) + 1))⁻¹ := by
  intro a b hab
  simpa [div_eq_inv_mul] using BrunSelberg.prime_count_Ioc_le hab hD

theorem primeIntervalDensity_rational {D : ℕ} (hD : 1 ≤ D)
    {L : ℚ} (lpos : 0 < L) (hL : L ≤ BrunSelberg.sieveDenominator D) :
    PrimeIntervalDensity D (L : ℝ)⁻¹ := by
  intro a b hab
  simpa [div_eq_inv_mul] using BrunSelberg.prime_count_Ioc_le_of_rational_denom hab hD lpos hL

theorem primeIntervalDensity_mono {D : ℕ} {α β : ℝ} (hα : PrimeIntervalDensity D α) (hab : α ≤ β) :
    PrimeIntervalDensity D β := by
  intro a b h
  exact (hα a b h).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (Nat.cast_le.mpr h))) _)

/-- Dyadic sieve support, using the uniform lower bound `log 2 ≥ 0.69`. -/
theorem primeIntervalDensity_dyadic {d : ℕ} (hd : 0 < d) :
    PrimeIntervalDensity (2^d) (100 / (69*(d:ℝ))) := by
  have hpow : 1 ≤ (2:ℕ)^d := one_le_pow₀ (by decide)
  apply primeIntervalDensity_mono (primeIntervalDensity_log hpow)
  have hlog : (69/100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlow : (69/100 : ℝ) * d ≤ Real.log (((2^d : ℕ) : ℝ)+1) := by
    calc
      _ ≤ (d:ℝ) * Real.log 2 := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hlog hdreal.le
      _ = Real.log (((2^d : ℕ) : ℝ)) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      _ ≤ _ := Real.log_le_log (by positivity) (by linarith)
  have hlpos : (0 : ℝ) < (69/100) * d := by positivity
  have h := one_div_le_one_div_of_le hlpos hlow
  rw [one_div] at h
  apply h.trans_eq
  field_simp [hdreal.ne']

/-- Thousandth-precision lower bounds used for the small dyadic supports. -/
def denominatorMilli : Vector ℕ 11 :=
  #v[1000, 2000, 2500, 3416, 4141, 4765, 5450, 6172, 6878, 7577, 8265]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem denominatorMilli_valid : ∀ d : Fin 11,
    ((denominatorMilli[d] : ℕ) : ℚ) / 1000 ≤ BrunSelberg.sieveDenominator (2 ^ (d : ℕ)) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem denominatorMilli_pos : ∀ d : Fin 11, 0 < denominatorMilli[d] := by decide +kernel

theorem primeIntervalDensity_small_dyadic (d : Fin 11) :
    PrimeIntervalDensity (2^(d:ℕ)) (1000 / denominatorMilli[d]) := by
  have Lpos : 0 < ((denominatorMilli[d] : ℕ) : ℚ) / 1000 := by
    exact div_pos (Nat.cast_pos.mpr (denominatorMilli_pos d)) (by norm_num)
  have h := primeIntervalDensity_rational (D := 2^(d:ℕ)) (one_le_pow₀ (by decide)) Lpos
    (denominatorMilli_valid d)
  push_cast at h
  simpa [div_eq_mul_inv] using h

private theorem prime_count_Icc_le {D a b : ℕ} {α : ℝ} (hd : PrimeIntervalDensity D α)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (((Icc a b).filter fun p ↦ p.Prime ∧ D ^ 2 < p).card : ℝ) ≤
      α * ((Icc a b).card : ℝ) + (D : ℝ) ^ 2 := by
  have heq : Icc a b = Ioc (a-1) b := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  have hlower : a - 1 ≤ b := by omega
  have count : ((Icc a b).card : ℝ) = (b : ℝ) - ((a-1 : ℕ) : ℝ) := by
    rw [heq, Nat.card_Ioc, Nat.cast_sub hlower]
  rw [count, heq]
  exact hd (a-1) b hlower

/-- Every lag is measured in the same direction, so any interval of lags is
mapped injectively into an interval of the same number of consecutive integers. -/
def PrimeLagAxis (D q R : ℕ) (A : Finset ℕ) : Prop :=
  (∀ k ∈ A, (q+k).Prime ∧ D^2 < q+k) ∨
  (R < q ∧ ∀ k ∈ A, (q-k).Prime ∧ D^2 < q-k)

private theorem count_prime_lags_le {a : Finset ℕ} {D q R i j : ℕ} {α : ℝ}
    (hd : PrimeIntervalDensity D α) (axis : PrimeLagAxis D q R a)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ R) :
    ((a ∩ Icc i j).card : ℝ) ≤ α * ((Icc i j).card : ℝ) + (D : ℝ)^2 := by
  let b := a ∩ Icc i j
  rcases axis with hf | ⟨hq, hb⟩
  · have subset : b.image (fun k ↦ q+k) ⊆
        (Icc (q+i) (q+j)).filter (fun p ↦ p.Prime ∧ D^2 < p) := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
      obtain ⟨hka, hki⟩ := mem_inter.mp hk
      have hkij := mem_Icc.mp hki
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hf k hka⟩
    have map_card : (b.image (fun k ↦ q+k)).card = b.card :=
      card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)
    have hc := prime_count_Icc_le hd (a := q+i) (b := q+j) (by omega) (by omega)
    have interval_card : (Icc (q+i) (q+j)).card = (Icc i j).card := by
      simp only [Nat.card_Icc]
      omega
    rw [interval_card] at hc
    exact (Nat.cast_le.mpr (map_card ▸ card_le_card subset)).trans hc
  · have subset : b.image (fun k ↦ q-k) ⊆
        (Icc (q-j) (q-i)).filter (fun p ↦ p.Prime ∧ D^2 < p) := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
      obtain ⟨hka, hki⟩ := mem_inter.mp hk
      have hkij := mem_Icc.mp hki
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hb k hka⟩
    have map_card : (b.image (fun k ↦ q-k)).card = b.card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      have hx' := (mem_Icc.mp (mem_inter.mp hx).2).2
      have hy' := (mem_Icc.mp (mem_inter.mp hy).2).2
      change q-x = q-y at hxy
      omega
    have hc := prime_count_Icc_le hd (a := q-j) (b := q-i) (by omega) (by omega)
    have interval_card : (Icc (q-j) (q-i)).card = (Icc i j).card := by
      simp only [Nat.card_Icc]
      omega
    rw [interval_card] at hc
    exact (Nat.cast_le.mpr (map_card ▸ card_le_card subset)).trans hc

private theorem even_prime_lags {D q R : ℕ} {a : Finset ℕ} (hD : 2 ≤ D)
    (hq : q.Prime) (hq₂ : q ≠ 2) (axis : PrimeLagAxis D q R a) :
    ∀ k ∈ a, Even k := by
  intro k hk
  have low : 2 ≤ D^2 := by nlinarith
  have odd_q := hq.odd_of_ne_two hq₂
  rcases axis with ha | ⟨hqR, ha⟩
  · obtain ⟨hp, hlarge⟩ := ha k hk
    have ho := hp.odd_of_ne_two (by omega)
    have he := (Nat.even_sub' (show q ≤ q+k by omega)).mpr
      (show Odd (q+k) ↔ Odd q from ⟨fun _ ↦ odd_q, fun _ ↦ ho⟩)
    simpa using he
  · obtain ⟨hp, hlarge⟩ := ha k hk
    have ho := hp.odd_of_ne_two (by omega)
    have hkq : k ≤ q := by omega
    have he := (Nat.even_sub' (show q-k ≤ q by omega)).mpr
      (show Odd q ↔ Odd (q-k) from ⟨fun _ ↦ ho, fun _ ↦ odd_q⟩)
    rwa [Nat.sub_sub_self hkq] at he

/-- Selberg's upper bound for the positive-exponent prime-axis lag factor. -/
theorem positive_prime_lags_le {a : Finset ℕ} {D q R : ℕ} {α : ℝ}
    (hR : 0 < R) (ha : a ⊆ Icc 1 R) (axis : PrimeLagAxis D q R a)
    (hα : 0 ≤ α) (hd : PrimeIntervalDensity D α) :
    ∑ k ∈ a, positiveWeight R k ≤ α * ((4/15) * R) + (D : ℝ)^2 * (385/1000) := by
  apply positive_weighted_count_le hR ha hα (by positivity)
  exact fun i j hi hij hj ↦ count_prime_lags_le hd axis hi hij hj

/-- Selberg's upper bound for the negative-exponent prime-axis lag factor. -/
theorem negative_prime_lags_le {a : Finset ℕ} {D q S R : ℕ} {α : ℝ}
    (hD : 2 ≤ D) (hS : 0 < S) (hSR : S ≤ R) (ha : a ⊆ Icc 1 R)
    (hq : q.Prime) (hq₂ : q ≠ 2) (axis : PrimeLagAxis D q R a)
    (hα : 0 ≤ α) (hd : PrimeIntervalDensity D α) :
    ∑ k ∈ a, negativeWeight R k ≤
      Real.sqrt S + α * ((4/3) * Real.sqrt R) + (D : ℝ)^2 / Real.sqrt S := by
  apply negative_weighted_count_le hS hSR ha (even_prime_lags hD hq hq₂ axis) hα (by positivity)
  exact fun i j hi hij hj ↦ count_prime_lags_le hd axis (by omega) hij hj

/-- Specializing the negative lag split to `S = D²` makes the two
remainder contributions equal. -/
theorem negative_prime_lags_square_le {a : Finset ℕ} {D q R : ℕ} {α : ℝ}
    (hD : 2 ≤ D) (hDR : D^2 ≤ R) (ha : a ⊆ Icc 1 R)
    (hq : q.Prime) (hq₂ : q ≠ 2) (axis : PrimeLagAxis D q R a)
    (hα : 0 ≤ α) (hd : PrimeIntervalDensity D α) :
    ∑ k ∈ a, negativeWeight R k ≤ (4/3)*α*Real.sqrt R + 2*D := by
  have hp : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hb := negative_prime_lags_le hD (by positivity : (0:ℕ)<D^2) hDR ha hq hq₂ axis hα hd
  rw [Nat.cast_pow, Real.sqrt_sq hp.le, pow_two, mul_div_cancel_right₀ _ hp.ne'] at hb
  linarith only [hb]

end OppermannP2.BrunLag
