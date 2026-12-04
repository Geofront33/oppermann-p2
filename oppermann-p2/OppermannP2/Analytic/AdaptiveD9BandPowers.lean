import OppermannP2.Analytic.BrunBudget

/-! The powers for a single marked rectangle move with the quarter-height.
Only the four common directed factors need new checks at a new height. -/

namespace OppermannP2.BrunBudget

set_option Elab.async false

theorem PowerWord.of_value {m : ℤ} {d w : ℕ} (hd : 0 < d)
    (bound : binaryPower ((m:ℝ)/d) ≤ value w) : PowerWord m d w := by
  have eq : (binaryPower ((m:ℝ)/d))^d = binaryPower (m:ℝ) := by
    unfold binaryPower
    rw [←Real.rpow_natCast, ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    field_simp [(Nat.cast_pos.mpr hd : (0:ℝ) < d).ne']
  have raised := pow_le_pow_left₀ (by unfold binaryPower; positivity) bound d
  rw [eq, value, div_pow] at raised
  unfold PowerWord
  split_ifs with nonnegative
  · have cast : ((m.toNat:ℕ):ℝ) = (m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg nonnegative
    rw [←cast, binaryPower, Real.rpow_natCast] at raised
    have inequality := (le_div_iff₀ (by positivity : 0 < (unit:ℝ)^d)).mp raised
    rw [mul_comm] at inequality
    exact_mod_cast inequality
  · have cast : (((-m).toNat:ℕ):ℝ) = -(m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
    have reciprocate : binaryPower (m:ℝ) = ((2:ℝ)^(-m).toNat)⁻¹ := by
      rw [←Real.rpow_natCast, cast, Real.rpow_neg (by norm_num : (0:ℝ)≤2), binaryPower, inv_inv]
    rw [reciprocate, ←one_div] at raised
    have inequality := (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^(-m).toNat)
      (by positivity : 0 < (unit:ℝ)^d)).mp raised
    rw [one_mul] at inequality
    exact_mod_cast inequality

theorem PowerWord.add {m j : ℤ} {d w v : ℕ} (hd : 0 < d) (base : PowerWord m d w)
    (factor : PowerWord j d v) : PowerWord (m+j) d (productWord w v) := by
  apply PowerWord.of_value hd
  have compose : binaryPower (((m+j:ℤ):ℝ)/d) = binaryPower ((m:ℝ)/d)*binaryPower ((j:ℝ)/d) := by
    unfold binaryPower
    rw [Int.cast_add, add_div, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  rw [compose]
  exact (mul_le_mul (powerWord_sound hd base) (powerWord_sound hd factor)
    (by unfold binaryPower; positivity) (by unfold value; positivity)).trans (productWord_sound w v)

attribute [local irreducible] PowerWord

structure HeightFactors where
  diagonal : ℕ
  quadratic : ℕ
  positive : ℕ
  negative : ℕ

def HeightFactors.Valid (r : ℕ) (f : HeightFactors) : Prop :=
  PowerWord (-(r:ℤ)) 8 f.diagonal ∧ PowerWord (-(r:ℤ)) 4 f.quadratic ∧
  PowerWord (-3*(r:ℤ)) 32 f.positive ∧ PowerWord (-5*(r:ℤ)) 32 f.negative

instance (r : ℕ) (f : HeightFactors) : Decidable (f.Valid r) := by
  unfold HeightFactors.Valid
  infer_instance

def Powers.shift (w : Powers) (f : HeightFactors) : Powers where
  diagonal := productWord w.diagonal f.diagonal
  positive := productWord w.positive f.positive
  negative := productWord w.negative f.negative
  lengthRatio := w.lengthRatio

private theorem add_using {m j target : ℤ} {d w v : ℕ} (hd : 0 < d)
    (adjust : target=m+j) (base : PowerWord m d w) (factor : PowerWord j d v) :
    PowerWord target d (productWord w v) := adjust.symm ▸ PowerWord.add hd base factor

private theorem shifted_numerators (p t j a r : ℕ) :
    diagonalNumerator p t j (a+r) = diagonalNumerator p t j a + -(r:ℤ) ∧
    positiveNumerator p t j (a+r) = positiveNumerator p t j a + -3*(r:ℤ) ∧
    negativeNumerator p t j (a+r) = negativeNumerator p t j a + -5*(r:ℤ) := by
  simp only [diagonalNumerator, positiveNumerator, negativeNumerator, Nat.cast_add]
  exact ⟨by omega, by omega, by omega⟩

theorem ValidPowers.of_shifted_fields {p t j a r : ℕ} {w next : Powers} {f : HeightFactors}
    (base : ValidPowers p t j a w) (factors : f.Valid r)
    (dg : next.diagonal=productWord w.diagonal f.diagonal) (ps : next.positive=productWord w.positive f.positive)
    (ng : next.negative=productWord w.negative f.negative) (ln : next.lengthRatio=w.lengthRatio) :
    ValidPowers p t j (a+r) next := by
  rcases base with ⟨d, p', q, l⟩
  rcases factors with ⟨df, _, pf, qf⟩
  obtain ⟨da, pa, qa⟩ := shifted_numerators p t j a r
  change PowerWord _ 8 next.diagonal ∧ PowerWord _ 32 next.positive ∧
    PowerWord _ 32 next.negative ∧ PowerWord _ 1 next.lengthRatio
  rw [dg,ps,ng,ln]
  exact ⟨add_using (Nat.succ_pos 7) da d df,
    add_using (Nat.succ_pos 31) pa p' pf, add_using (Nat.succ_pos 31) qa q qf, l⟩

#print axioms PowerWord.add
#print axioms ValidPowers.of_shifted_fields

end OppermannP2.BrunBudget
