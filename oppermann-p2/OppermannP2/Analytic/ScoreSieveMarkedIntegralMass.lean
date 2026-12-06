import OppermannP2.Analytic.ScoreSieveMarkedIntegralAbel

namespace OppermannP2.ScoreSieveMarked

open Real Set Finset
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (reciprocalRadius reciprocalRadius_antitone)
open scoped Interval

noncomputable section

private def taperRate (c t : ℝ) : ℝ := (1 - richert * c) / (c - t) ^ 2

private theorem taper_derivative {c t : ℝ} (h : t < c) :
    HasDerivAt (taper c) (taperRate c t) t := by
  have dt := hasDerivAt_id t
  have hz := sub_ne_zero.mpr h.ne'
  convert ((dt.const_mul richert).const_sub 1).div (dt.const_sub c) hz using 1
  · rfl
  · simp [taperRate]
    ring

private theorem taperRate_continuous {c i j : ℝ} (hj : j < c) :
    ContinuousOn (taperRate c) (Set.Icc i j) := by
  unfold taperRate
  exact continuousOn_const.div (by fun_prop)
    (fun t ht => pow_ne_zero _ (sub_ne_zero.mpr (ht.2.trans_lt hj).ne'))

private def excess (t : ℝ) := (firstSeam - t) ^ 2 / (grossHeight - t)

private def excessRate (t : ℝ) :=
  -(firstSeam - t) * (2 * (grossHeight - t) - (firstSeam - t)) / (grossHeight - t) ^ 2

private theorem excess_derivative {t : ℝ} (h : t < grossHeight) :
    HasDerivAt excess (excessRate t) t := by
  have dt := hasDerivAt_id t
  have hz := sub_ne_zero.mpr h.ne'
  convert ((dt.const_sub firstSeam).pow 2).div (dt.const_sub grossHeight) hz using 1
  · rfl
  · simp [excessRate]
    ring

private def firstRate (t : ℝ) :=
  ordinaryHeight * taperRate grossHeight t +
    (-richert * excess t + (1 - richert * t) * excessRate t) / (4 * ordinaryHeight)

private theorem first_derivative {t : ℝ} (h : t < grossHeight) :
    HasDerivAt firstWeight (firstRate t) t := by
  have dt := hasDerivAt_id t
  have hz := sub_ne_zero.mpr h.ne'
  have hh := ((taper_derivative h).const_mul ordinaryHeight).add
    ((((dt.const_mul richert).const_sub 1).mul (excess_derivative h)).div_const (4 * ordinaryHeight))
  convert hh using 1
  · funext x
    simp only [firstWeight, excess, id_eq, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp [firstRate]

private theorem firstRate_continuous :
    ContinuousOn firstRate (Set.Icc ordinaryHeight firstSeam) := by
  have h : firstSeam < grossHeight := by norm_num
  have hne t (ht : t ∈ Set.Icc ordinaryHeight firstSeam) : grossHeight - t ≠ 0 :=
    sub_ne_zero.mpr (ht.2.trans_lt h).ne'
  have ht : ContinuousOn (taperRate grossHeight) (Set.Icc ordinaryHeight firstSeam) :=
    taperRate_continuous h
  have he : ContinuousOn excess (Set.Icc ordinaryHeight firstSeam) := by
    unfold excess
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hne
  have hd : ContinuousOn excessRate (Set.Icc ordinaryHeight firstSeam) := by
    unfold excessRate
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => pow_ne_zero _ (hne t ht))
  unfold firstRate
  fun_prop

private theorem firstRate_nonpos {t : ℝ} (ht : t ≤ firstSeam) : firstRate t ≤ 0 := by
  have hg : 0 < grossHeight - t := by norm_num at ht ⊢; linarith
  have hw : 0 ≤ 1 - richert * t := by norm_num at ht ⊢; linarith
  have hseam : 0 ≤ firstSeam - t := sub_nonneg.mpr ht
  have he : 0 ≤ excess t := by unfold excess; positivity
  have hd : excessRate t ≤ 0 := by
    unfold excessRate
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hseam)
    norm_num at ht ⊢
    linarith
  have htaper : taperRate grossHeight t ≤ 0 := by
    unfold taperRate
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  unfold firstRate
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) htaper)
    (div_nonpos_of_nonpos_of_nonneg
      (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) he)
        (mul_nonpos_of_nonneg_of_nonpos hw hd)) (by norm_num))

private theorem weight_nonneg {t : ℝ} (ht : t ≤ lastHeight) : 0 ≤ weight t := by
  have hG : 0 < grossHeight - t := by norm_num at ht ⊢; linarith
  have hB : 0 < spatialHeight - t := by norm_num at ht ⊢; linarith
  have hw : 0 ≤ 1 - richert * t := by norm_num at ht ⊢; linarith
  have hlevel : 0 < level t := by
    unfold level
    exact div_pos (lt_min hG (by positivity)) (by norm_num)
  unfold weight
  positivity

private theorem radius_small {t : ℝ} (ht : 124 ≤ t) : reciprocalRadius t ≤ 0.000001 := by
  apply (reciprocalRadius_antitone (by norm_num : (0 : ℝ) < 124) ht).trans
  change 151.3 / (4 * (124 : ℝ)^4) + 151.3 / (5 * (124 : ℝ)^5) +
    151.3 / (124 : ℝ)^5 ≤ 0.000001
  norm_num

private theorem error_small {t w : ℝ} (ht : 124 ≤ t) (hw : 0 ≤ w) (hwb : w ≤ 1 / 4) :
    w * reciprocalRadius t ≤ 0.00000025 :=
  (mul_le_mul_of_nonneg_left (radius_small ht) hw).trans
    (by linarith only [mul_le_mul_of_nonneg_right hwb (by norm_num : (0 : ℝ) ≤ 0.000001)])

private theorem sum_primeBand_split {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℕ → ℝ) :
    (∑ p ∈ primeBand a c, f p) =
      (∑ p ∈ primeBand a b, f p) + ∑ p ∈ primeBand b c, f p := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hset : primeBand a c = primeBand a b ∪ primeBand b c := by
    ext p
    simp only [Finset.mem_union, mem_primeBand ha hc, mem_primeBand ha hb, mem_primeBand hb hc]
    constructor
    · rintro ⟨hp, hal, har⟩
      rcases le_or_gt (p : ℝ) b with h | h
      · exact Or.inl ⟨hp, hal, h⟩
      · exact Or.inr ⟨hp, h, har⟩
    · rintro (⟨hp, hal, hbr⟩ | ⟨hp, hbl, hcr⟩)
      · exact ⟨hp, hal, hbr.trans hbc⟩
      · exact ⟨hp, hab.trans_lt hbl, hcr⟩
  rw [hset, sum_union]
  exact Finset.disjoint_left.mpr fun p hp hq =>
    ((mem_primeBand hb hc).mp hq).2.1.not_ge ((mem_primeBand ha hb).mp hp).2.2

private theorem score_mem {a b L : ℝ} (hL : 0 < L) {p : ℕ}
    (hp : p ∈ primeBand (exp (a * L)) (exp (b * L))) : log p / L ∈ Set.Icc a b := by
  obtain ⟨_, hl, hu⟩ := (mem_primeBand (exp_nonneg _) (exp_nonneg _)).mp hp
  have hpl := (exp_pos _).trans hl
  have lo := log_le_log (exp_pos _) hl.le
  have hi := log_le_log hpl hu
  rw [log_exp] at lo hi
  exact ⟨(le_div_iff₀ hL).mpr lo, (div_le_iff₀ hL).mpr hi⟩

theorem marked_open_mass_le_at_1000 (theta : Theta4) {L : ℝ} (hL : 1000 ≤ L) :
    (∑ p ∈ primeBand (exp (ordinaryHeight * L)) (exp (lastHeight * L)),
      weight (log p / L) / p) ≤ markedIntegral + 0.00000075 := by
  have hp : 0 < L := by linarith
  have h₁ : 124 ≤ ordinaryHeight * L := by norm_num; linarith
  have h₂ : 124 ≤ firstSeam * L := by norm_num; linarith
  have h₃ : 124 ≤ secondSeam * L := by norm_num; linarith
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
    error_small h₁ (by norm_num [firstWeight, taper]) (by norm_num [firstWeight, taper])
  have hmm : middleWeight firstSeam * reciprocalRadius (firstSeam * L) ≤ 0.00000025 :=
    error_small h₂ (by norm_num [middleWeight, taper]) (by norm_num [middleWeight, taper])
  have hll : finalWeight secondSeam * reciprocalRadius (secondSeam * L) ≤ 0.00000025 :=
    error_small h₃ (by norm_num [finalWeight, taper]) (by norm_num [finalWeight, taper])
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

/-- Marked reciprocal harmonic mass for any finite selection of primes in the
sieve's physical range. Both possible integral endpoints are allowed. -/
theorem marked_prime_mass_lt_at_1000 (theta : Theta4) {L : ℝ} (hL : 1000 ≤ L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ exp (ordinaryHeight * L) ≤ p ∧
      (p : ℝ) ≤ exp (lastHeight * L)) :
    (∑ p ∈ P, weight (log p / L) / p) < 0.24592282 := by
  classical
  let a := exp (ordinaryHeight * L)
  let b := exp (lastHeight * L)
  let e : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) = a)
  have hp : 0 < L := by linarith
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
  have hbnd : 124 ≤ ordinaryHeight * L := by norm_num; linarith
  have hlarge : (1000000 : ℝ) ≤ a := by
    have he : (1 + (124 : ℝ) / 4) ≤ exp ((ordinaryHeight * L) / 4) := by
      have ht : (1 + (124 : ℝ) / 4) ≤ (ordinaryHeight * L) / 4 + 1 := by
        simpa only [add_comm] using
          (add_le_add_right (div_le_div_of_nonneg_right hbnd (by norm_num : (0 : ℝ) ≤ 4)) 1)
      exact ht.trans (Real.add_one_le_exp _)
    have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ 1 + (124 : ℝ) / 4) he 4
    have hexp : exp ((ordinaryHeight * L) / 4) ^ 4 = a := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rw [hexp] at hpow
    exact (by norm_num : (1000000 : ℝ) ≤ (1 + (124 : ℝ) / 4) ^ 4).trans hpow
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
  have hbulk := marked_open_mass_le_at_1000 theta hL
  change (∑ p ∈ primeBand a b, weight (log p / L) / (p : ℝ)) ≤ _ at hbulk
  linarith only [hsum, hEnd, hout, hbulk, marked_integral_lt]

theorem marked_open_mass_le (theta : Theta4) {L : ℝ} (hL : 1430 ≤ L) :
    (∑ p ∈ primeBand (exp (ordinaryHeight * L)) (exp (lastHeight * L)),
      weight (log p / L) / p) ≤ markedIntegral + 0.00000075 :=
  marked_open_mass_le_at_1000 theta (by linarith only [hL])

theorem marked_prime_mass_lt (theta : Theta4) {L : ℝ} (hL : 1430 ≤ L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ exp (ordinaryHeight * L) ≤ p ∧
      (p : ℝ) ≤ exp (lastHeight * L)) :
    (∑ p ∈ P, weight (log p / L) / p) < 0.24592282 :=
  marked_prime_mass_lt_at_1000 theta (by linarith only [hL]) P hP

theorem marked_prime_mass_le (theta : Theta4) {L : ℝ} (hL : 1430 ≤ L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ exp (ordinaryHeight * L) ≤ p ∧
      (p : ℝ) ≤ exp (lastHeight * L)) :
    (∑ p ∈ P, weight (log p / L) / p) ≤ 0.246150 :=
  (marked_prime_mass_lt theta hL P hP).le.trans (by norm_num)

#print axioms marked_prime_mass_lt_at_1000

end

end OppermannP2.ScoreSieveMarked
