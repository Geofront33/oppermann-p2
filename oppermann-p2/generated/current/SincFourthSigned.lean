import SincFourthWeighted

namespace OppermannP2.SincFourthDiagonal

open Finset Real

noncomputable section

def sameFrequency (a b : ℕ) (kl : ℤ × ℤ) : Prop :=
  kl.1 * (b : ℤ) = kl.2 * (a : ℤ)

instance (a b : ℕ) (kl : ℤ × ℤ) : Decidable (sameFrequency a b kl) :=
  inferInstanceAs (Decidable (kl.1 * (b : ℤ) = kl.2 * (a : ℤ)))

/-- Read the magnitudes on only one sign of the original frequency set. -/
def oriented (F : Finset ℤ) (z : ℤ) : Finset ℕ :=
  (F.filter fun k => 0 < z*k).image Int.natAbs

private theorem reconstruct {z k : ℤ} (hz : z = 1 ∨ z = -1) (hk : 0 < z*k) :
    k = z*(k.natAbs : ℤ) := by
  rcases hz with rfl | rfl
  · have kp : 0 < k := by simpa using hk
    simp [abs_of_pos kp]
  · have kn : k < 0 := by simpa using hk
    simp [abs_of_neg kn]

private theorem sign_right {a b : ℕ} {z k l : ℤ} (ap : 0 < a) (bp : 0 < b)
    (cross : k*(b : ℤ) = l*(a : ℤ)) (hk : 0 < z*k) : 0 < z*l := by
  have br : (0 : ℤ) < b := by exact_mod_cast bp
  have ar : (0 : ℤ) ≤ a := by exact_mod_cast ap.le
  have eq : (z*k)*(b : ℤ) = (z*l)*(a : ℤ) := by rw [mul_assoc, cross, ← mul_assoc]
  have h := eq ▸ mul_pos hk br
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn ar)) h

private theorem oriented_sum (F G : Finset ℤ) {a b : ℕ} (ap : 0 < a) (bp : 0 < b)
    {z : ℤ} (hz : z = 1 ∨ z = -1) (s : ℝ) :
    (∑ kl ∈ ((F ×ˢ G).filter (sameFrequency a b)).filter (fun kl => 0 < z*kl.1),
      term (s*a) kl.1.natAbs) =
    ∑ kl ∈ ((oriented F z) ×ˢ (oriented G z)).filter (fun kl => kl.1*b = kl.2*a),
      term (s*a) kl.1 := by
  let read (kl : ℤ × ℤ) : ℕ × ℕ := (kl.1.natAbs, kl.2.natAbs)
  let U := ((F ×ˢ G).filter (sameFrequency a b)).filter (fun kl => 0 < z*kl.1)
  let V := ((oriented F z) ×ˢ (oriented G z)).filter (fun kl => kl.1*b = kl.2*a)
  have signs (kl : ℤ × ℤ) (h : kl ∈ U) : 0 < z*kl.1 ∧ 0 < z*kl.2 := by
    obtain ⟨hf, hs⟩ := mem_filter.mp h
    exact ⟨hs, sign_right ap bp (mem_filter.mp hf).2 hs⟩
  have inject : Set.InjOn read (↑U : Set (ℤ × ℤ)) := by
    intro kl hkl xy hxy eq
    obtain ⟨hk, hl⟩ := signs kl hkl
    obtain ⟨hx, hy⟩ := signs xy hxy
    apply Prod.ext
    · rw [reconstruct hz hk, reconstruct hz hx]
      exact congrArg (fun n : ℕ => z*(n : ℤ)) (congrArg Prod.fst eq)
    · rw [reconstruct hz hl, reconstruct hz hy]
      exact congrArg (fun n : ℕ => z*(n : ℤ)) (congrArg Prod.snd eq)
  have image : U.image read = V := by
    ext uv
    constructor
    · intro huv
      obtain ⟨kl, hkl, rfl⟩ := mem_image.mp huv
      obtain ⟨hk, hl⟩ := signs kl hkl
      obtain ⟨hprod, hcross⟩ := mem_filter.mp (mem_filter.mp hkl).1
      obtain ⟨hF, hG⟩ := mem_product.mp hprod
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_image.mpr ⟨kl.1, mem_filter.mpr ⟨hF, hk⟩, rfl⟩
      · exact mem_image.mpr ⟨kl.2, mem_filter.mpr ⟨hG, hl⟩, rfl⟩
      change kl.1 * (b : ℤ) = kl.2 * (a : ℤ) at hcross
      simpa only [read, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcross
    · intro huv
      obtain ⟨hprod, hab⟩ := mem_filter.mp huv
      obtain ⟨hF, hG⟩ := mem_product.mp hprod
      obtain ⟨k, hk, hu⟩ := mem_image.mp hF
      obtain ⟨l, hl, hv⟩ := mem_image.mp hG
      obtain ⟨hkF, hks⟩ := mem_filter.mp hk
      obtain ⟨hlG, hls⟩ := mem_filter.mp hl
      have abs_eq : k.natAbs*b = l.natAbs*a := by rw [hu, hv]; exact hab
      have signed : (k.natAbs : ℤ)*(b : ℤ) = (l.natAbs : ℤ)*(a : ℤ) := by
        exact_mod_cast abs_eq
      have cross : k*(b : ℤ) = l*(a : ℤ) := by
        rw [reconstruct hz hks, reconstruct hz hls, mul_assoc, signed, ← mul_assoc]
      exact mem_image.mpr ⟨(k, l),
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hkF, hlG⟩, cross⟩, hks⟩,
        Prod.ext hu hv⟩
  change (∑ kl ∈ U, term (s*a) kl.1.natAbs) = ∑ kl ∈ V, term (s*a) kl.1
  rw [← image, sum_image inject]

/-- A nonzero equal rational frequency has a single common sign.
The two sign classes of actual ordered pairs map bijectively onto
the two corresponding unsigned collision sets. -/
theorem signed_equal_frequency_sum_eq (F G : Finset ℤ) {a b : ℕ} (ap : 0 < a) (bp : 0 < b)
    (nonzero : ∀ k ∈ F, k ≠ 0) (s : ℝ) :
    (∑ kl ∈ (F ×ˢ G).filter (sameFrequency a b), term (s*a) kl.1.natAbs) =
      (∑ kl ∈ ((oriented F 1) ×ˢ (oriented G 1)).filter (fun kl => kl.1*b = kl.2*a),
        term (s*a) kl.1) +
      (∑ kl ∈ ((oriented F (-1)) ×ˢ (oriented G (-1))).filter (fun kl => kl.1*b = kl.2*a),
        term (s*a) kl.1) := by
  rw [← oriented_sum F G ap bp (z := 1) (Or.inl rfl),
      ← oriented_sum F G ap bp (z := -1) (Or.inr rfl)]
  simp only [sum_filter, ← sum_add_distrib, one_mul, neg_mul, neg_pos]
  apply sum_congr rfl
  intro kl hkl
  have hn := nonzero kl.1 (mem_product.mp hkl).1
  by_cases h : sameFrequency a b kl
  · rcases lt_or_gt_of_ne hn with hl | hl
    · simp [h, hl, not_lt_of_ge hl.le]
    · simp [h, hl, not_lt_of_ge hl.le]
  · simp [h]

/-- The signed sinc fourth power is exactly the unsigned kernel term. -/
theorem signed_term_eq (s : ℝ) (k : ℤ) :
    (sin (π*(k : ℝ)/s)/(π*(k : ℝ)/s))^4 = term s k.natAbs := by
  have abs_cast : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  rw [term, abs_cast]
  rcases le_or_gt 0 (k : ℝ) with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_neg hn, mul_neg, neg_div, sin_neg, neg_div_neg_eq]

/-- Both sinc-square factors in the actual equal-phase product combine
into the fourth-power kernel, with the original column scale. -/
theorem signed_product_eq {s : ℝ} {a b : ℕ} {k l : ℤ}
    (sp : 0 < s) (ap : 0 < a) (bp : 0 < b) (h : k*(b : ℤ) = l*(a : ℤ)) :
    (sin (π*(k : ℝ)/(s*a))/(π*(k : ℝ)/(s*a)))^2 *
      (sin (π*(l : ℝ)/(s*b))/(π*(l : ℝ)/(s*b)))^2 =
      term (s*a) k.natAbs := by
  have ar : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ap.ne'
  have br : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
  have ratio : (k : ℝ)/(a : ℝ) = (l : ℝ)/(b : ℝ) :=
    (div_eq_div_iff ar br).2 (by exact_mod_cast h)
  have arg : π*(k : ℝ)/(s*a) = π*(l : ℝ)/(s*b) := by
    calc
      _ = π/s*((k : ℝ)/a) := by field_simp
      _ = π/s*((l : ℝ)/b) := by rw [ratio]
      _ = _ := by field_simp
  rw [← arg, ← pow_add]
  exact signed_term_eq (s*a) k

/-- The half-integer phase factors agree on a collision of rational
frequencies with odd denominators. -/
theorem same_frequency_even_difference {a b : ℕ} {k l : ℤ} (ha : Odd a) (hb : Odd b)
    (cross : k*(b : ℤ) = l*(a : ℤ)) : Even (k-l) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have za : (a : ℤ) = 2*(u : ℤ)+1 := by exact_mod_cast hu
  have zb : (b : ℤ) = 2*(v : ℤ)+1 := by exact_mod_cast hv
  rw [za, zb] at cross
  refine ⟨l*(u : ℤ)-k*(v : ℤ), ?_⟩
  nlinarith only [cross]

def signedWeightedCollision (S : Finset ℕ) (F G : Finset ℤ) (s : ℝ) : ℝ :=
  ∑ ab ∈ S ×ˢ S,
    (∑ kl ∈ (F ×ˢ G).filter (sameFrequency ab.1 ab.2), term (s*ab.1) kl.1.natAbs) /
      ((ab.1 : ℝ)*ab.2)

theorem signed_weighted_eq (S : Finset ℕ) (F G : Finset ℤ) (s : ℝ)
    (positive : ∀ d ∈ S, 0 < d) (nonzero : ∀ k ∈ F, k ≠ 0) :
    signedWeightedCollision S F G s =
      weightedCollision S (oriented F 1) (oriented G 1) s +
      weightedCollision S (oriented F (-1)) (oriented G (-1)) s := by
  unfold signedWeightedCollision weightedCollision
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro ab hab
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  rw [signed_equal_frequency_sum_eq F G (positive _ ha) (positive _ hb) nonzero, add_div]

theorem signed_weighted_collision_le_moment (S : Finset ℕ) (F G : Finset ℤ)
    {s L B : ℝ} (sp : 0 < s) (lp : 0 < L) (threshold : (s*L)^3 ≤ 30)
    (positive : ∀ d ∈ S, 0 < d) (nonzero : ∀ k ∈ F, k ≠ 0)
    (moment : SincFourthGcdBudget.gcdMoment S L ≤ B) :
    signedWeightedCollision S F G s ≤ (2*s/3)*B := by
  have side (z : ℤ) := (weighted_collision_le S (oriented F z) (oriented G z)
    sp lp threshold positive).trans (mul_le_mul_of_nonneg_left moment (by positivity))
  rw [signed_weighted_eq S F G s positive nonzero]
  exact (add_le_add (side 1) (side (-1))).trans_eq (by ring)

theorem signed_weighted_collision_in_short_box (S : Finset ℕ) (F G : Finset ℤ)
    {N : ℕ} {s L Q : ℝ} (size : 2 ≤ N) (even : Even N)
    (hL : 512 ≤ L) (sp : 0 < s) (qp : 0 < Q)
    (threshold : (s*L)^3 ≤ 30) (physical : (N : ℝ)/L = 4/(30 : ℝ)^(1/3 : ℝ)*Q)
    (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) (nonzero : ∀ k ∈ F, k ≠ 0) :
    signedWeightedCollision S F G s ≤
      (2*s/3)*min (2.8*Q^3) (0.55+0.061*min (log N) (max 0 (log Q))) := by
  have positive (d : ℕ) (hd : d ∈ S) : 0 < d := by have := (short d hd).1; omega
  exact signed_weighted_collision_le_moment S F G sp (by linarith only [hL]) threshold
    positive nonzero (SincFourthGcdBudget.gcd_moment_physical S size even hL qp physical short)

theorem odd_column_sum (P : ℕ) :
    (∑ j ∈ Ico P (2*P), (2*(j : ℝ)+1)) = 3*(P : ℝ)^2 := by
  have odd_prefix (n : ℕ) : (∑ j ∈ range n, (2*(j : ℝ)+1)) = (n : ℝ)^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  have part := sum_range_add_sum_Ico (fun j : ℕ => 2*(j : ℝ)+1) (show P ≤ 2*P by omega)
  rw [odd_prefix, odd_prefix, Nat.cast_mul, Nat.cast_ofNat] at part
  linarith only [part, show (2*(P : ℝ))^2 = 4*(P : ℝ)^2 by ring]

/-- Sum the linear dependence on the actual odd columns of the long box.
The true long scale is `M = 2*P`, so its cost is exactly `M²/r`
times the uniform clipped gcd estimate, for any column masks. -/
theorem signed_weighted_odd_columns_of_moment (J : Finset ℕ) (S : ℕ → Finset ℕ)
    (F G : ℕ → Finset ℤ) {P : ℕ} {r L B : ℝ}
    (rp : 0 < r) (lp : 0 < L) (B0 : 0 ≤ B) (threshold : (8*(P : ℝ)/r*L)^3 ≤ 30)
    (long : J ⊆ Ico P (2*P))
    (positive : ∀ j ∈ J, ∀ d ∈ S j, 0 < d)
    (nonzero : ∀ j ∈ J, ∀ k ∈ F j, k ≠ 0)
    (moment : ∀ j ∈ J, SincFourthGcdBudget.gcdMoment (S j) L ≤ B) :
    (∑ j ∈ J, signedWeightedCollision (S j) (F j) (G j) (2*(2*(j : ℝ)+1)/r)) ≤
      (2*(P : ℝ))^2/r*B := by
  have bound (j : ℕ) (hj : j ∈ J) :
      signedWeightedCollision (S j) (F j) (G j) (2*(2*(j : ℝ)+1)/r) ≤
        (4*B/(3*r))*(2*(j : ℝ)+1) := by
    have last : (j : ℝ)+1 ≤ 2*(P : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (mem_Ico.mp (long hj)).2)
    have sj : 0 < 2*(2*(j : ℝ)+1)/r := by positivity
    have sj_le : 2*(2*(j : ℝ)+1)/r ≤ 8*(P : ℝ)/r :=
      div_le_div_of_nonneg_right (by linarith only [last]) rp.le
    have clip : (2*(2*(j : ℝ)+1)/r*L)^3 ≤ 30 :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right sj_le lp.le) _).trans threshold
    exact (signed_weighted_collision_le_moment (S j) (F j) (G j) sj lp clip
      (positive j hj) (nonzero j hj) (moment j hj)).trans_eq (by ring)
  calc
    _ ≤ ∑ j ∈ J, (4*B/(3*r))*(2*(j : ℝ)+1) := sum_le_sum bound
    _ = (4*B/(3*r)) * ∑ j ∈ J, (2*(j : ℝ)+1) := by rw [mul_sum]
    _ ≤ (4*B/(3*r)) * (∑ j ∈ Ico P (2*P), (2*(j : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg long (fun j _ _ => by positivity))
        (by positivity)
    _ = _ := by rw [odd_column_sum]; ring

theorem signed_weighted_odd_columns (J : Finset ℕ) (S : ℕ → Finset ℕ)
    (F G : ℕ → Finset ℤ) {P N : ℕ} {r L Q : ℝ}
    (rp : 0 < r) (size : 2 ≤ N) (even : Even N)
    (hL : 512 ≤ L) (qp : 0 < Q)
    (threshold : (8*(P : ℝ)/r*L)^3 ≤ 30)
    (physical : (N : ℝ)/L = 4/(30 : ℝ)^(1/3 : ℝ)*Q)
    (long : J ⊆ Ico P (2*P))
    (short : ∀ j ∈ J, ∀ d ∈ S j, N ≤ d ∧ d < 2*N ∧ Odd d)
    (nonzero : ∀ j ∈ J, ∀ k ∈ F j, k ≠ 0) :
    (∑ j ∈ J, signedWeightedCollision (S j) (F j) (G j) (2*(2*(j : ℝ)+1)/r)) ≤
      (2*(P : ℝ))^2/r*min (2.8*Q^3) (0.55+0.061*min (log N) (max 0 (log Q))) := by
  have ln : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have inner : 0 ≤ min (log (N : ℝ)) (max 0 (log Q)) := le_min ln (le_max_left _ _)
  exact signed_weighted_odd_columns_of_moment J S F G rp (by linarith only [hL])
    (le_min (by positivity) (by linarith only [inner])) threshold long
    (fun j hj d hd => by have := (short j hj d hd).1; omega) nonzero
    (fun j hj => SincFourthGcdBudget.gcd_moment_physical (S j) size even hL qp physical (short j hj))

end

end OppermannP2.SincFourthDiagonal
