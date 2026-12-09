import ShiftedMainGeometry
import ShiftedAddressesFromVolume
import TailHeight
import Batteries.Tactic.OpenPrivate

/-! The window geometry and square debit needed by the lower ray. The
rounding estimate pays the single half-integer loss explicitly. -/

namespace OppermannP2.ShiftedWindowAt968

open Real Finset LegendreP2 TentTailCount
open TailHeight (height2 height2_log)
open private squareCount from OppermannP2.Analytic.TentTailCount

noncomputable section
open scoped Classical

theorem log_floor {n : ℕ} (height : 1398 ≤ height2 n) : 968 ≤ logReference n := by
  rw [← height2_log n]
  have scale := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [Real.log_two_gt_d9,scale]

theorem log_floor_900 {n : ℕ} (height : 1300 ≤ height2 n) : 900 ≤ logReference n := by
  rw [← height2_log n]
  have scale := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [Real.log_two_gt_d9,scale]

theorem log_floor_866 {n : ℕ} (height : 1250 ≤ height2 n) : 866 ≤ logReference n := by
  rw [← height2_log n]
  have scale := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [Real.log_two_gt_d9,scale]

theorem log_floor_846 {n : ℕ} (height : 1230 ≤ height2 n) : 846 ≤ logReference n := by
  rw [← height2_log n]
  have scale := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [Real.log_two_gt_d9,scale]

theorem rounded_radius_600 {n H : ℕ} (height : 600 ≤ logReference n)
    (length : 0.99*sqrt (reference n) ≤ (H:ℝ)) :
    (0.49:ℝ)*H ≤ (halfRadius H:ℝ) ∧
      (0.4949:ℝ)*sqrt (reference n) ≤ (halfRadius H:ℝ) ∧
      reference n^(14/29:ℝ) ≤ (halfRadius H:ℝ) := by
  let L := logReference n
  have xp : 0 < reference n := by
    have x0 : 0 ≤ reference n := Nat.cast_nonneg _
    refine (eq_or_lt_of_le x0).resolve_left ?_
    intro zero
    change 600 ≤ log (reference n) at height
    rw [← zero,log_zero] at height
    norm_num at height
  have rootEq : sqrt (reference n) = exp (L/2) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos xp]
    congr 1
    ring
  have big : (5000:ℝ) ≤ sqrt (reference n) := by
    rw [rootEq]
    have g := pow_div_factorial_le_exp (L/2) (by positivity : 0 ≤ L/2) 2
    norm_num [Nat.factorial_succ] at g
    have low : (300:ℝ) ≤ L/2 := by linarith only [height]
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 300) low 2
    linarith only [p,g]
  have hNat : H ≤ 2*halfRadius H+1 := by unfold halfRadius; omega
  have hR : (H:ℝ) ≤ 2*(halfRadius H:ℝ)+1 := by exact_mod_cast hNat
  have wide := mul_le_mul_of_nonneg_left big (by norm_num : (0:ℝ) ≤ 0.99)
  have first : 0.49*(H:ℝ) ≤ (halfRadius H:ℝ) := by linarith only [hR,length,wide]
  have second : 0.4949*sqrt (reference n) ≤ (halfRadius H:ℝ) := by linarith only [hR,length,big]
  have last : reference n^(14/29:ℝ) ≤ 0.4949*sqrt (reference n) := by
    have grow : (1:ℝ)/0.4949 ≤ exp (L/58) := by
      have elementary := add_one_le_exp (L/58)
      linarith only [elementary,height]
    have scaled := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by norm_num : (0:ℝ) < 0.4949)).mp grow)
      (exp_nonneg (L*(14/29:ℝ)))
    rw [rpow_def_of_pos xp,rootEq,show L/2 = L/58+L*(14/29:ℝ) by ring,exp_add]
    nlinarith only [scaled]
  exact ⟨first,second,last.trans second⟩

theorem rounded_radius_846 {n H : ℕ} (height : 846 ≤ logReference n)
    (length : 0.99*sqrt (reference n) ≤ (H:ℝ)) :
    (0.49:ℝ)*H ≤ (halfRadius H:ℝ) ∧
      (0.4949:ℝ)*sqrt (reference n) ≤ (halfRadius H:ℝ) ∧
      reference n^(14/29:ℝ) ≤ (halfRadius H:ℝ) :=
  rounded_radius_600 (by linarith only [height]) length

theorem rounded_radius_866 {n H : ℕ} (height : 866 ≤ logReference n)
    (length : 0.99*sqrt (reference n) ≤ (H:ℝ)) :
    (0.49:ℝ)*H ≤ (halfRadius H:ℝ) ∧
      (0.4949:ℝ)*sqrt (reference n) ≤ (halfRadius H:ℝ) ∧
      reference n^(14/29:ℝ) ≤ (halfRadius H:ℝ) :=
  rounded_radius_846 (by linarith only [height]) length

theorem window_parameters_600 {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A)
    (hab : A ≤ B) (hb : B ≤ n^2+2*n) (height : 600 ≤ logReference n)
    (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    0 < reference n ∧ 2 ≤ B-A ∧ reference n/2 ≤ A ∧
      (A:ℝ)+2*halfRadius (B-A) ≤ reference n ∧
      0.4949*sqrt (reference n) ≤ halfRadius (B-A) := by
  have xp : 0 < reference n := by exact_mod_cast (show 0 < n^2+2*n by omega)
  obtain ⟨_,radius,_⟩ := rounded_radius_600 height length
  have x2 : (8:ℝ) ≤ reference n := by
    exact_mod_cast (show 8 ≤ n^2+2*n by nlinarith)
  have sq : (2.8:ℝ) ≤ sqrt (reference n) := (le_sqrt (by norm_num) xp.le).2
    ((by norm_num : (2.8:ℝ)^2 ≤ 8).trans x2)
  have wide : 2 ≤ B-A := by
    have h : 2 ≤ ((B-A:ℕ):ℝ) := by linarith only [sq,length]
    exact_mod_cast h
  have q : (n:ℝ)^2 ≤ A := by exact_mod_cast ha
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lo : reference n/2 ≤ A := by
    change ((n^2+2*n:ℕ):ℝ)/2 ≤ A
    push_cast
    nlinarith only [q,mul_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg _) (sub_nonneg.mpr hnR)]
  have hiNat : A+2*halfRadius (B-A) ≤ n^2+2*n := by unfold halfRadius; omega
  have hi : (A:ℝ)+2*halfRadius (B-A) ≤ reference n := by
    change _ ≤ ((n^2+2*n:ℕ):ℝ)
    exact_mod_cast hiNat
  exact ⟨xp,wide,lo,hi,radius⟩

theorem window_parameters_866 {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A)
    (hab : A ≤ B) (hb : B ≤ n^2+2*n) (height : 866 ≤ logReference n)
    (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    0 < reference n ∧ 2 ≤ B-A ∧ reference n/2 ≤ A ∧
      (A:ℝ)+2*halfRadius (B-A) ≤ reference n ∧
      0.4949*sqrt (reference n) ≤ halfRadius (B-A) :=
  window_parameters_600 hn ha hab hb (by linarith only [height]) length

theorem rounded_radius {n H : ℕ} (height : 968 ≤ logReference n)
    (length : 0.99*sqrt (reference n) ≤ (H:ℝ)) :
    (0.49:ℝ)*H ≤ (halfRadius H:ℝ) ∧
      (0.4949:ℝ)*sqrt (reference n) ≤ (halfRadius H:ℝ) ∧
      reference n^(14/29:ℝ) ≤ (halfRadius H:ℝ) :=
  rounded_radius_866 (by linarith only [height]) length

theorem window_parameters {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A)
    (hab : A ≤ B) (hb : B ≤ n^2+2*n) (height : 968 ≤ logReference n)
    (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    0 < reference n ∧ 2 ≤ B-A ∧ reference n/2 ≤ A ∧
      (A:ℝ)+2*halfRadius (B-A) ≤ reference n ∧
      0.4949*sqrt (reference n) ≤ halfRadius (B-A) :=
  window_parameters_866 hn ha hab hb (by linarith only [height]) length

private theorem scaledExpDecay {L Lmin : ℝ} (positive : 0 < Lmin) (hl : Lmin ≤ L) :
    L * exp (-L/9) ≤ 5040 * 9^7 / Lmin^6 := by
  have lp : 0 < L := positive.trans_le hl
  have growth := pow_div_factorial_le_exp (L/9) (by positivity) 7
  norm_num [Nat.factorial_succ] at growth
  have inverse : exp (-L/9) ≤ ((L/9)^7/5040)⁻¹ := by
    rw [show -L/9 = -(L/9) by ring, exp_neg]
    exact inv_anti₀ (by positivity) growth
  calc
    _ ≤ L * ((L/9)^7/5040)⁻¹ := mul_le_mul_of_nonneg_left inverse lp.le
    _ = 5040 * 9^7 / L^6 := by field_simp [lp.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos positive _)
      (pow_le_pow_left₀ positive.le hl 6)

/-- The square-factor deduction on the actual triangular support. -/
theorem square_count_small_at_600 {n A B : ℕ} (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 600 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) :
    (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m).card : ℝ) <
      0.000001 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) := by
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  let t := exp (L/9)
  have lp : 0 < L := by dsimp [L]; linarith only [height]
  have xp : 0 < reference n := by
    have nonneg : 0 ≤ reference n := Nat.cast_nonneg _
    by_contra! zero
    have hz : reference n = 0 := le_antisymm zero nonneg
    have pos := lp
    rw [show L = log (reference n) from rfl,hz,log_zero] at pos
    exact (lt_irrefl _ pos)
  have rp : 0 < r := lt_of_lt_of_le (rpow_pos_of_pos xp _) radius
  have tp : 0 < t := exp_pos _
  have two : (2:ℝ) ≤ t := (by linarith only [lp,height] : (2:ℝ) ≤ L/9+1).trans (add_one_le_exp _)
  have cutoff_ge : t ≤ cutoff n := exp_le_exp.mpr (by
    change L/9 ≤ (31/250 : ℝ)*L
    linarith only [lp])
  have zp : 1 < cutoff n := by linarith only [two,cutoff_ge]
  have reciprocal : 1 / (cutoff n - 1) ≤ 2 * exp (-L/9) := by
    rw [show -L/9 = -(L/9) by ring, exp_neg]
    change 1 / (cutoff n - 1) ≤ 2 / t
    apply (div_le_div_iff₀ (sub_pos.mpr zp) tp).mpr
    linarith only [two,cutoff_ge]
  have cube : reference n^(1/3 : ℝ) ≤ r * exp (-L/9) := by
    have ratio : reference n^(1/3 : ℝ) ≤ reference n^(14/29 : ℝ) * exp (-L/9) := by
      rw [rpow_def_of_pos xp, rpow_def_of_pos xp, ← exp_add]
      apply exp_le_exp.mpr
      change L*(1/3:ℝ) ≤ L*(14/29:ℝ) + -L/9
      linarith only [lp]
    exact ratio.trans (mul_le_mul_of_nonneg_right radius (exp_pos _).le)
  have damp : 6 * exp (-L/9) < 0.000001 * V := by
    have volume := ShiftedAddresses.volume_lower theta (by linarith only [height])
    have decay := scaledExpDecay (by norm_num : (0:ℝ) < 600) height
    apply lt_of_mul_lt_mul_right (a := (31/250 : ℝ) * L) _ (by positivity)
    calc
      _ = (6 * (31/250 : ℝ)) * (L * exp (-L/9)) := by ring
      _ ≤ (6 * (31/250 : ℝ)) * (5040*9^7/(600 : ℝ)^6) :=
        mul_le_mul_of_nonneg_left decay (by norm_num)
      _ < (0.000001 : ℝ) * (14/25) := by norm_num
      _ < _ := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left volume (by norm_num)
  calc
    _ ≤ 2 * r / (cutoff n-1) + 2 * reference n^(1/3 : ℝ) := squareCount ha hab hb zp
    _ ≤ 6 * exp (-L/9) * r := by
      have small := mul_le_mul_of_nonneg_left reciprocal (show 0 ≤ 2*r by positivity)
      rw [mul_one_div] at small
      linarith only [small, cube]
    _ < _ := by
      have bound := mul_lt_mul_of_pos_right damp rp
      linarith only [bound]

theorem square_count_small_at_846 {n A B : ℕ} (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) :
    (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m).card : ℝ) <
      0.000001 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) :=
  square_count_small_at_600 ha hab hb theta (by linarith only [height]) radius

theorem square_count_small_at_866 {n A B : ℕ} (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 866 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) :
    (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m).card : ℝ) <
      0.000001 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) :=
  square_count_small_at_846 ha hab hb theta (by linarith only [height]) radius

theorem square_count_small_at_968 {n A B : ℕ} (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 968 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) :
    (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m).card : ℝ) <
      0.000001 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) :=
  square_count_small_at_866 ha hab hb theta (by linarith only [height]) radius

#print axioms log_floor_846
#print axioms rounded_radius_866
#print axioms window_parameters_866
#print axioms square_count_small_at_846

end
end OppermannP2.ShiftedWindowAt968
