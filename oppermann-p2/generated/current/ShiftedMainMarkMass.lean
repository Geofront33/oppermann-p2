import OppermannP2.Analytic.ScoreSieveMarkedIntegralMass
import Batteries.Tactic.OpenPrivate

/-! The three Abel integrals are unchanged. The endpoint remainder applies
once the logarithm of the first prime cutoff is at least 90. -/

namespace OppermannP2.ShiftedMainMarkMass

open Real Set Finset ScoreSieveMarked
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (reciprocalRadius reciprocalRadius_antitone)
open scoped Interval
open private taperRate taper_derivative taperRate_continuous first_derivative firstRate_continuous firstRate_nonpos
  weight_nonneg sum_primeBand_split score_mem from OppermannP2.Analytic.ScoreSieveMarkedIntegralMass

noncomputable section

private theorem error_small_at_90 {t w : ℝ} (ht : 90 ≤ t) (hw : 0 ≤ w) (hwb : w ≤ 1/4) :
    w*reciprocalRadius t ≤ 0.00000025 := by
  have raw : reciprocalRadius t ≤ 0.000001 := by
    apply (reciprocalRadius_antitone (by norm_num : (0:ℝ) < 90) ht).trans
    change 151.3/(4*(90:ℝ)^4)+151.3/(5*(90:ℝ)^5)+151.3/(90:ℝ)^5 ≤ 0.000001
    norm_num
  exact (mul_le_mul_of_nonneg_left raw hw).trans
    (by linarith only [mul_le_mul_of_nonneg_right hwb (by norm_num : (0:ℝ) ≤ 0.000001)])

theorem marked_open_mass_le_from_90 (theta : Theta4) {L : ℝ} (hL : 90 ≤ ordinaryHeight * L) :
    (∑ p ∈ primeBand (exp (ordinaryHeight * L)) (exp (lastHeight * L)),
      weight (log p / L) / p) ≤ markedIntegral + 0.00000075 := by
  have hp : 0 < L := by
    have h := hL
    norm_num at h
    linarith only [h]
  have h₁ := hL
  have h₂ : 90 ≤ firstSeam*L := hL.trans (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
  have h₃ : 90 ≤ secondSeam*L := hL.trans (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
  have hfirst := weighted_log_band_le theta hp (by norm_num : 0 < ordinaryHeight)
    (by norm_num : ordinaryHeight ≤ firstSeam) (by linarith only [h₁])
    (fun t ht => first_derivative (ht.2.trans_lt (by norm_num))) firstRate_continuous
    (fun t ht => firstRate_nonpos ht.2)
    (by norm_num [firstWeight, taper])
  have hmiddle := weighted_log_band_le theta (w := middleWeight) hp (by norm_num : 0 < firstSeam)
    (by norm_num : firstSeam ≤ secondSeam) (by linarith only [h₂])
    (fun t ht => (taper_derivative (ht.2.trans_lt (by norm_num : secondSeam < grossHeight))).const_mul ordinaryHeight)
    ((taperRate_continuous (by norm_num : secondSeam < grossHeight)).const_mul ordinaryHeight)
    (fun t _ => mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num [taperRate] : 1 - richert * grossHeight ≤ 0)
        (sq_nonneg (grossHeight - t))))
    (by norm_num [middleWeight, taper])
  have hlast := weighted_log_band_le theta (w := finalWeight) hp (by norm_num : 0 < secondSeam)
    (by norm_num : secondSeam ≤ lastHeight) (by linarith only [h₃])
    (fun t ht => (taper_derivative (ht.2.trans_lt (by norm_num : lastHeight < spatialHeight))).const_mul
      (ordinaryHeight / 2))
    ((taperRate_continuous (by norm_num : lastHeight < spatialHeight)).const_mul (ordinaryHeight / 2))
    (fun t _ => mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num [taperRate] : 1 - richert * spatialHeight ≤ 0)
        (sq_nonneg (spatialHeight - t))))
    (by norm_num [finalWeight, taper])
  have hff : firstWeight ordinaryHeight * reciprocalRadius (ordinaryHeight * L) ≤ 0.00000025 :=
    error_small_at_90 h₁ (by norm_num [firstWeight, taper]) (by norm_num [firstWeight, taper])
  have hmm : middleWeight firstSeam * reciprocalRadius (firstSeam * L) ≤ 0.00000025 :=
    error_small_at_90 h₂ (by norm_num [middleWeight, taper]) (by norm_num [middleWeight, taper])
  have hll : finalWeight secondSeam * reciprocalRadius (secondSeam * L) ≤ 0.00000025 :=
    error_small_at_90 h₃ (by norm_num [finalWeight, taper]) (by norm_num [finalWeight, taper])
  have ho₁ : exp (ordinaryHeight * L) ≤ exp (firstSeam * L) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
  have ho₂ : exp (firstSeam * L) ≤ exp (secondSeam * L) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
  have ho₃ : exp (secondSeam * L) ≤ exp (lastHeight * L) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
  rw [sum_primeBand_split (exp_nonneg _) ho₁ (ho₂.trans ho₃), sum_primeBand_split (exp_nonneg _) ho₂ ho₃]
  have e₁ : (∑ p ∈ primeBand (exp (ordinaryHeight * L)) (exp (firstSeam * L)), weight (log p / L) / p) =
      ∑ p ∈ primeBand (exp (ordinaryHeight * L)) (exp (firstSeam * L)), firstWeight (log p / L) / p :=
    sum_congr rfl fun p h => by rw [weight_first (score_mem hp h).2]
  have e₂ : (∑ p ∈ primeBand (exp (firstSeam * L)) (exp (secondSeam * L)), weight (log p / L) / p) =
      ∑ p ∈ primeBand (exp (firstSeam * L)) (exp (secondSeam * L)), middleWeight (log p / L) / p :=
    sum_congr rfl fun p h => by obtain ⟨lo, hi⟩ := score_mem hp h; rw [weight_middle lo hi]
  have e₃ : (∑ p ∈ primeBand (exp (secondSeam * L)) (exp (lastHeight * L)), weight (log p / L) / p) =
      ∑ p ∈ primeBand (exp (secondSeam * L)) (exp (lastHeight * L)), finalWeight (log p / L) / p :=
    sum_congr rfl fun p h => by obtain ⟨lo, hi⟩ := score_mem hp h; rw [weight_final lo hi]
  rw [e₁, e₂, e₃]
  unfold markedIntegral
  linarith only [hfirst, hmiddle, hlast, hff, hmm, hll]

theorem marked_open_mass_le_from_100 (theta : Theta4) {L : ℝ} (hL : 100 ≤ ordinaryHeight * L) :
    (∑ p ∈ primeBand (exp (ordinaryHeight * L)) (exp (lastHeight * L)),
      weight (log p / L) / p) ≤ markedIntegral + 0.00000075 :=
  marked_open_mass_le_from_90 theta (by linarith only [hL])

/-- Marked reciprocal harmonic mass for any finite selection of primes in the
sieve's physical range. Both possible integral endpoints are allowed. -/
theorem marked_prime_mass_lt_from_90 (theta : Theta4) {L : ℝ} (hL : 90 ≤ ordinaryHeight * L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ exp (ordinaryHeight * L) ≤ p ∧
      (p : ℝ) ≤ exp (lastHeight * L)) :
    (∑ p ∈ P, weight (log p / L) / p) < 0.24592282 := by
  classical
  let a := exp (ordinaryHeight * L)
  let b := exp (lastHeight * L)
  let e : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) = a)
  have hp : 0 < L := by
    have h := hL
    norm_num at h
    linarith only [h]
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have he : e ⊆ P := filter_subset _ _
  have hsc : P \ e ⊆ primeBand a b := by
    intro p h
    obtain ⟨hpP, hpe⟩ := mem_sdiff.mp h
    obtain ⟨hprime, hl, hu⟩ := hP p hpP
    have hne : a ≠ p := fun eq => hpe (mem_filter.mpr ⟨hpP, eq.symm⟩)
    exact (mem_primeBand ha.le hb.le).mpr ⟨hprime, lt_of_le_of_ne hl hne, hu⟩
  have hout := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => weight (log p / L) / (p : ℝ)) hsc
    (fun p h _ => div_nonneg (weight_nonneg (score_mem (p := p) hp h).2) (Nat.cast_nonneg p))
  have hel : e ⊆ {⌊a⌋₊} := by
    intro p h
    have eq := (mem_filter.mp h).2
    rw [Finset.mem_singleton, ← eq, Nat.floor_natCast]
  have hlarge : (1000000:ℝ) ≤ a := by
    have step : (1+(90:ℝ)/5) ≤ exp ((ordinaryHeight*L)/5) := by
      have ht := div_le_div_of_nonneg_right hL (by norm_num : (0:ℝ) ≤ 5)
      exact (show (1+(90:ℝ)/5) ≤ (ordinaryHeight*L)/5+1 by linarith only [ht]).trans
        (Real.add_one_le_exp _)
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+90/5) step 5
    have hexp : exp ((ordinaryHeight*L)/5)^5 = a := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rw [hexp] at hpow
    exact (by norm_num : (1000000:ℝ) ≤ (1+90/5)^5).trans hpow
  have htop : weight ordinaryHeight / a ≤ 0.00000025 := by
    have hq : weight ordinaryHeight ≤ 1 / 4 := by
      rw [weight_first (by norm_num)]
      norm_num [firstWeight, taper]
    exact (div_le_div_of_nonneg_right hq ha.le).trans
      (by
        have ht := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (0 : ℝ) < 1000000) hlarge
        exact ht.trans_eq (by norm_num))
  have heq : (∑ p ∈ e, weight (log p / L) / (p : ℝ)) = (e.card : ℝ) * (weight ordinaryHeight / a) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply sum_congr rfl
    intro p hp
    rw [(mem_filter.mp hp).2]
    have harg : log a / L = ordinaryHeight := by
      dsimp only [a]
      rw [log_exp]
      field_simp
    rw [harg]
  have hecard : (e.card : ℝ) ≤ 1 := by
    have h := Finset.card_le_card hel
    rw [Finset.card_singleton] at h
    exact_mod_cast h
  have hEnd : (∑ p ∈ e, weight (log p / L) / (p : ℝ)) ≤ 0.00000025 := by
    rw [heq]
    have hnon : 0 ≤ weight ordinaryHeight / a :=
      div_nonneg (weight_nonneg (by norm_num)) ha.le
    exact (mul_le_mul_of_nonneg_right hecard hnon).trans (by simpa using htop)
  have hsum := sum_sdiff (f := fun p : ℕ => weight (log p / L) / (p : ℝ)) he
  have hbulk := marked_open_mass_le_from_90 theta hL
  change (∑ p ∈ primeBand a b, weight (log p / L) / (p : ℝ)) ≤ _ at hbulk
  linarith only [hsum, hEnd, hout, hbulk, marked_integral_lt]

theorem marked_prime_mass_lt_from_100 (theta : Theta4) {L : ℝ} (hL : 100 ≤ ordinaryHeight * L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ exp (ordinaryHeight * L) ≤ p ∧
      (p : ℝ) ≤ exp (lastHeight * L)) :
    (∑ p ∈ P, weight (log p / L) / p) < 0.24592282 :=
  marked_prime_mass_lt_from_90 theta (by linarith only [hL]) P hP

theorem marked_prime_mass_lt_from_120 (theta : Theta4) {L : ℝ} (hL : 120 ≤ ordinaryHeight * L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ exp (ordinaryHeight * L) ≤ p ∧
      (p : ℝ) ≤ exp (lastHeight * L)) :
    (∑ p ∈ P, weight (log p / L) / p) < 0.24592282 :=
  marked_prime_mass_lt_from_100 theta (by linarith only [hL]) P hP

#print axioms marked_prime_mass_lt_from_90

end
end OppermannP2.ShiftedMainMarkMass
