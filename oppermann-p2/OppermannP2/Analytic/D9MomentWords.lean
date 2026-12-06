import OppermannP2.Analytic.D9ComponentMoments
import OppermannP2.Analytic.D9DensityMean

/-! Directed integer checks for the reusable density moments and the D7
norm. The norm receipt is verified by squaring its proposed root. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget

theorem componentMoment_word_bound {ι : Type*} (s : Finset ι)
    (weight distance : ι → ℝ) (slope : ℝ) (weightWord decayWord : ι → ℕ)
    (weight_le : ∀ k∈s, weight k ≤ value (weightWord k))
    (decay_le : ∀ k∈s, momentDecay slope (distance k) ≤ value (decayWord k)) :
    componentMoment s weight distance slope ≤ value (∑ k∈s, productWord (weightWord k) (decayWord k)) := by
  unfold componentMoment
  calc
    _ ≤ ∑ k∈s, value (productWord (weightWord k) (decayWord k)) := by
      apply sum_le_sum
      intro k hk
      have positive : 0 ≤ momentDecay slope (distance k) := (binaryPower_pos _).le
      have word_nonneg : 0 ≤ value (weightWord k) := by unfold value; positivity
      exact (mul_le_mul (weight_le k hk) (decay_le k hk) positive word_nonneg).trans
        (productWord_sound _ _)
    _ = _ := by unfold value; rw [Nat.cast_sum,sum_div]

theorem momentDecay_word_bound {slope distance denominator : ℕ} {word : ℕ}
    (positive : 0<denominator) (power : PowerWord (-(slope*distance:ℕ):ℤ) denominator word) :
    momentDecay ((slope:ℝ)/denominator) distance ≤ value word := by
  unfold momentDecay
  have eq : -((slope:ℝ)/denominator)*distance = ((-(slope*distance:ℕ):ℤ):ℝ)/denominator := by
    push_cast
    ring
  rw [eq]
  exact powerWord_sound positive power

theorem diagonalPart_word_bound {p t j a word : ℕ}
    (power : PowerWord (diagonalNumerator p t j a) 8 word) :
    diagonalPart p t j a ≤ value (scaleWord word 255 100) := by
  unfold diagonalPart
  rw [show (2.55:ℝ)=(255:ℝ)/100 by norm_num]
  exact (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) power) (by norm_num)).trans
    (scaleWord_sound _ _ _ (by decide))

private theorem scaledLag_word_bound {exponent : ℤ} {α : ℝ} {word root c d : ℕ}
    (power : PowerWord exponent 32 word) (root_bound : sqrt α ≤ value root) (den : 0<d) :
    ((c:ℝ)/d)*sqrt α*binaryPower ((exponent:ℝ)/32) ≤
      value (scaleWord (productWord root word) c d) := by
  rw [mul_assoc]
  have powered := powerWord_sound (by decide : 0<32) power
  have root_nonneg : 0 ≤ value root := by unfold value; positivity
  have pair := (mul_le_mul root_bound powered (binaryPower_pos _).le root_nonneg).trans (productWord_sound _ _)
  exact (mul_le_mul_of_nonneg_left pair (by positivity)).trans (scaleWord_sound _ _ _ den)

theorem positivePart_word_bound {p t j a word root : ℕ} {α : ℝ}
    (power : PowerWord (positiveNumerator p t j a) 32 word) (root_bound : sqrt α ≤ value root) :
    positivePart p t j a α ≤ value (scaleWord (productWord root word) 972 100) := by
  unfold positivePart
  rw [show (9.72:ℝ)=(972:ℝ)/100 by norm_num]
  exact scaledLag_word_bound power root_bound (by decide)

theorem negativePart_word_bound {p t j a word root : ℕ} {β : ℝ}
    (power : PowerWord (negativeNumerator p t j a) 32 word) (root_bound : sqrt β ≤ value root) :
    negativePart p t j a β ≤ value (scaleWord (productWord root word) 2620 100) := by
  unfold negativePart
  rw [show (26.20:ℝ)=(2620:ℝ)/100 by norm_num]
  exact scaledLag_word_bound power root_bound (by decide)

theorem lengthFactor_word_bound {p j word root : ℕ}
    (power : PowerWord ((j:ℤ)-p) 1 word) (checked : (unit+word)*unit ≤ root^2) :
    lengthFactor p j ≤ value root := by
  have ratio := powerWord_sound (by decide : 0<1) power
  push_cast at ratio
  have sum : 1+value word = value (unit+word) := by
    unfold value
    rw [Nat.cast_add,add_div]
    have unit_ne : (unit:ℝ)≠0 := by positivity
    rw [div_self unit_ne]
  unfold lengthFactor
  apply le_trans _ (sqrt_value_le_of_square checked)
  apply sqrt_le_sqrt
  rw [←sum]
  simpa only [div_one] using add_le_add_right ratio 1

def momentNormSquare (a b c eta first second third : ℕ) : ℕ :=
  eta*(a^2*first+b^2*second+c^2*third)

theorem momentNorm_word_bound {A B C E X Y Z : ℝ} {a b c eta first second third root : ℕ}
    (a_nonneg : 0≤A) (b_nonneg : 0≤B) (c_nonneg : 0≤C)
    (e_nonneg : 0≤E) (x_nonneg : 0≤X) (y_nonneg : 0≤Y) (z_nonneg : 0≤Z)
    (ha : A≤value a) (hb : B≤value b) (hc : C≤value c) (he : E≤value eta)
    (hx : X≤value first) (hy : Y≤value second) (hz : Z≤value third)
    (checked : momentNormSquare a b c eta first second third ≤ root^2*unit^2) :
    sqrt (E*(A^2*X+B^2*Y+C^2*Z)) ≤ value root := by
  have h a (v : ℝ) (n : 0≤v) (l : v≤value a) : v^2 ≤ value a^2 :=
    pow_le_pow_left₀ n l 2
  have inner : A^2*X+B^2*Y+C^2*Z ≤ value a^2*value first+value b^2*value second+
      value c^2*value third :=
    add_le_add (add_le_add (mul_le_mul (h a A a_nonneg ha) hx x_nonneg (sq_nonneg _))
      (mul_le_mul (h b B b_nonneg hb) hy y_nonneg (sq_nonneg _)))
      (mul_le_mul (h c C c_nonneg hc) hz z_nonneg (sq_nonneg _))
  have nn : 0≤E*(A^2*X+B^2*Y+C^2*Z) := by positivity
  have eta_nonneg : 0≤value eta := e_nonneg.trans he
  have scaled : value eta*(value a^2*value first+value b^2*value second+value c^2*value third)
      ≤ value root^2 := by
    let q : ℝ := unit
    have positive : 0<q := by dsimp [q]; positivity
    have word_check : (momentNormSquare a b c eta first second third : ℝ) ≤ ((root:ℝ)^2)*q^2 := by
      dsimp [q]
      exact_mod_cast checked
    calc
      _ = (momentNormSquare a b c eta first second third : ℝ)/q^4 := by
        have cast_square : (momentNormSquare a b c eta first second third : ℝ) =
            (eta:ℝ)*((a:ℝ)^2*first+(b:ℝ)^2*second+(c:ℝ)^2*third) := by
          unfold momentNormSquare
          push_cast
          rfl
        rw [cast_square]
        change ((eta:ℝ)/q)*(((a:ℝ)/q)^2*((first:ℝ)/q)+((b:ℝ)/q)^2*((second:ℝ)/q)+
          ((c:ℝ)/q)^2*((third:ℝ)/q)) = _
        field_simp
      _ ≤ (root:ℝ)^2*q^2/q^4 := div_le_div_of_nonneg_right word_check (by positivity)
      _ = _ := by
        change (root:ℝ)^2*q^2/q^4=((root:ℝ)/q)^2
        field_simp
  apply le_of_sq_le_sq _ (by unfold value; positivity)
  rw [sq_sqrt nn]
  exact (mul_le_mul he inner (by positivity) eta_nonneg).trans scaled

#print axioms componentMoment_word_bound
#print axioms momentDecay_word_bound
#print axioms momentNorm_word_bound
#print axioms positivePart_word_bound
#print axioms negativePart_word_bound
#print axioms lengthFactor_word_bound

end OppermannP2.D9CoarseProfile
