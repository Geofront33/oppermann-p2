import OppermannP2.Analytic.TentTailCount
import OppermannP2.Analytic.ScoreSieveSpatialBudget

/-! Open-window count from the normalized harmonic and spatial estimates.
The two analytic inputs share the actual radius and Euler product. -/

namespace OppermannP2.ScoreSieveCount

open Finset Real LegendreP2 TentTailCount
open scoped Classical
open private half_endpoints half_length from OppermannP2.Analytic.TailModel

noncomputable section

theorem radius_of_window_at_1000 {n H : ℕ} (height : 1000 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ (H:ℝ)) :
    0.49 * (H:ℝ) ≤ (halfRadius H:ℝ) ∧
    200 * reference n^(14/29:ℝ) ≤ (halfRadius H:ℝ) := by
  let L := logReference n
  have xp : 0 < reference n := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (n^2+2*n) : (0:ℝ) ≤ reference n) with h | h
    · change 1000 ≤ log (reference n) at height
      rw [show reference n = 0 from h.symm, log_zero] at height
      norm_num at height
    · exact h
  have rootEq : sqrt (reference n) = exp (L/2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp]
    change exp (L*(1/2:ℝ)) = exp (L/2)
    congr 1
    ring
  have wide : (100:ℝ) ≤ H := by
    rw [rootEq] at length
    have growth := add_one_le_exp (L/2)
    linarith only [height, growth, length]
  have hn : 100 ≤ H := by exact_mod_cast wide
  have rounded : 0.49 * (H:ℝ) ≤ (halfRadius H:ℝ) := by
    have hnat : 49*H ≤ 100*halfRadius H := by unfold halfRadius; omega
    have hcoe : (49:ℝ)*H ≤ 100*(halfRadius H:ℝ) := by exact_mod_cast hnat
    linarith only [hcoe]
  have radiusLower := (mul_le_mul_of_nonneg_left length (by norm_num : (0:ℝ) ≤ 0.49)).trans rounded
  have positiveExponent : 0 ≤ L/58 := by linarith only [height]
  have grown : (200:ℝ)/0.4851 ≤ exp (L/58) := by
    have baseLower : (17:ℝ) ≤ L/58 := by linarith only [height]
    have p := pow_div_factorial_le_exp (L/58) positiveExponent 3
    norm_num [Nat.factorial_succ] at p
    have compare := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17) baseLower 3
    linarith only [p, compare]
  have ratio : 200 * reference n^(14/29:ℝ) ≤ 0.4851 * sqrt (reference n) := by
    rw [rootEq, rpow_def_of_pos xp,
      show L/2 = log (reference n)*(14/29:ℝ) + L/58 by dsimp [L]; ring, exp_add]
    have scaled := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ) < 0.4851)).mp grown)
      (exp_nonneg (log (reference n)*(14/29:ℝ)))
    linarith only [scaled]
  exact ⟨rounded, ratio.trans (by linarith only [radiusLower])⟩

theorem radius_of_window {n H : ℕ} (height : 1430 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ (H:ℝ)) :
    0.49 * (H:ℝ) ≤ (halfRadius H:ℝ) ∧
    200 * reference n^(14/29:ℝ) ≤ (halfRadius H:ℝ) :=
  radius_of_window_at_1000 (by linarith only [height]) length

theorem count_of_budget_at_1000 {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    {margin denominator : ℝ} (marginPos : 0 ≤ margin-(112/125:ℝ)*0.000001)
    (constant : (112/125:ℝ)/denominator ≤ (margin-(112/125)*0.000001)*(0.49*0.56/(31/250)))
    (mass : margin *
      ((halfRadius (B-A):ℝ) * Volume.sieveVolume (cutoff n)) ≤ signedMass n A B) :
    ((B-A:ℕ):ℝ) / (denominator * logReference n) < (((Ioo A B).filter IsP2).card:ℝ) := by
  let H : ℝ := (B-A:ℕ)
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  have L0 : 1000 ≤ L := height
  have Lpos : 0 < L := by linarith only [L0]
  have Hpos : 0 < H := by dsimp [H]; exact_mod_cast Nat.sub_pos_of_lt hab
  obtain ⟨rounded, radius⟩ := radius_of_window_at_1000 L0 length
  have bpos : 0 ≤ reference n^(14/29:ℝ) := rpow_nonneg (Nat.cast_nonneg _) _
  have radius' : reference n^(14/29:ℝ) ≤ r := by dsimp [r]; linarith only [radius,bpos]
  have density := volume_lower_at_1000 theta L0
  have count := count_open_of_mass_at_1000 hn ha hab.le hb theta L0 radius' mass
  have density' : (0.56:ℝ) / ((31/250:ℝ)*L) ≤ V := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (0.56:ℝ) = 14/25 by norm_num]
    exact density.le
  have amount : (0.49*0.56/(31/250):ℝ) * (H/L) ≤ r*V := by
    have mul := mul_le_mul rounded density' (show 0 ≤ 0.56 / ((31/250:ℝ)*L) by positivity)
      (Nat.cast_nonneg _)
    exact le_trans (le_of_eq (by ring)) mul
  have ratio : (112/125:ℝ) * (H/(denominator*L)) ≤ (margin-(112/125:ℝ)*0.000001)*(r*V) := by
    have near := mul_le_mul_of_nonneg_left amount marginPos
    have scaled := mul_le_mul_of_nonneg_right constant (div_nonneg Hpos.le Lpos.le)
    rw [mul_assoc] at scaled
    have lhs : (112/125:ℝ) * (H/(denominator*L)) = ((112/125:ℝ)/denominator)*(H/L) := by ring
    rw [lhs]
    exact scaled.trans near
  exact lt_of_mul_lt_mul_left (ratio.trans_lt count) (by norm_num)

theorem count_of_budget {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4)
    (height : 1430 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    {margin denominator : ℝ} (marginPos : 0 ≤ margin-(112/125:ℝ)*0.000001)
    (constant : (112/125:ℝ)/denominator ≤ (margin-(112/125)*0.000001)*(0.49*0.56/(31/250)))
    (mass : margin *
      ((halfRadius (B-A):ℝ) * Volume.sieveVolume (cutoff n)) ≤ signedMass n A B) :
    ((B-A:ℕ):ℝ) / (denominator * logReference n) < (((Ioo A B).filter IsP2).card:ℝ) :=
  count_of_budget_at_1000 hn ha hab hb theta (by linarith only [height]) length marginPos constant mass

#print axioms count_of_budget_at_1000

theorem count_at {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4)
    (height : 2093 * log 2 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (mass : (0.0087 - ScoreSieveSpatialBudget.envelope (logReference n)) *
      ((halfRadius (B-A):ℝ) * Volume.sieveVolume (cutoff n)) ≤ signedMass n A B) :
    ((B-A:ℕ):ℝ) / (450 * logReference n) < (((Ioo A B).filter IsP2).card:ℝ) := by
  apply count_of_budget hn ha hab hb theta (by linarith only [height, log_two_gt_d9]) length
    (margin := 0.0087-0.00778) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (ScoreSieveSpatialBudget.envelope_lt height).le _)
    (mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le)).trans mass

theorem count_tapered_at {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4)
    (height : 2064 * log 2 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (mass : (0.0087 - ScoreSieveSpatialBudget.taperedEnvelope (logReference n)) *
      ((halfRadius (B-A):ℝ) * Volume.sieveVolume (cutoff n)) ≤ signedMass n A B) :
    ((B-A:ℕ):ℝ) / (5000 * logReference n) < (((Ioo A B).filter IsP2).card:ℝ) := by
  apply count_of_budget hn ha hab hb theta (by linarith only [height, log_two_gt_d9]) length
    (margin := 0.0087-0.00861) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (ScoreSieveSpatialBudget.tapered_envelope_lt height).le _)
    (mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le)).trans mass

#print axioms radius_of_window
#print axioms count_at
#print axioms count_tapered_at

end
end OppermannP2.ScoreSieveCount
