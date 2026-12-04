module

public import LegendreP2.Weight
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

/-! The four terms in the final addition in `verify_weighted_support.cpp`.
The comparison hypotheses below refer to actual weighted sums of integers.
Only the integer division and the combination of the four terms are executed
by these lemmas, rather than the analytic subroutines producing those inputs. -/
namespace LegendreP2.WeightedCertificate
open LegendreP2.DoubleMark

noncomputable def debit (Y : ℝ) (m : ℕ) : ℝ :=
  (m.primeFactorsList.dedup.map fun p => max 0 (Y - score p)).sum

noncomputable def refund (J Y : ℝ) (m : ℕ) : ℝ :=
  match m.primeFactorsList.dedup with
  | [] => 0
  | p :: qs => (qs.map fun q => max 0 (J - Y - (score p + score q))).sum

private theorem charge_difference (J Y : ℝ) (p : ℕ) (qs : List ℕ) :
    (qs.map (fun q => netCharge J Y (score q) (score p + score q) true)).sum =
    (qs.map (fun q => max 0 (Y - score q))).sum -
    (qs.map (fun q => max 0 (J - Y - (score p + score q)))).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih]; unfold netCharge credit; simp; ring

/-- Subset refunds (in either grid, with either cutoff on the cofactor) can
all be bounded by the same upper envelope on each actual integer. -/
theorem maximal_weight (J Y : ℝ) (m : ℕ) :
    weight J Y (fun p q => score p + score q) (fun _ _ => true) m =
      3 * Y - J - debit Y m + refund J Y m := by
  unfold weight debit refund
  cases m.primeFactorsList.dedup with
  | nil => simp
  | cons p qs => simp only [List.map_cons, List.sum_cons, charge_difference]; ring

/-- A proof that a rounded box credit belongs under the common upper
envelope, including when the box is left unused. -/
theorem selected_credit_le (J Y : ℝ) (p q : ℕ) (cap : ℝ) (useBox : Bool)
    (hcap : useBox = true → score p + score q ≤ cap) :
    credit J Y cap useBox ≤ max 0 (J - Y - (score p + score q)) := by
  cases useBox with
  | false => exact le_max_left _ _
  | true =>
    simp only [credit, if_true]
    exact max_le_max_left _ (by linarith [hcap rfl])

/-- The list in the maximal refund contains each prime divisor other than
the smallest one exactly once. -/
theorem refund_eq_prime_sum {m : ℕ} (hm : 1 < m) (J Y : ℝ) :
    refund J Y m = ∑ q ∈ m.primeFactors.erase m.minFac,
      max 0 (J - Y - (score m.minFac + score q)) := by
  have hmem : m.minFac ∈ m.primeFactorsList.dedup := List.mem_dedup.mpr
    ((Nat.mem_primeFactorsList (by omega)).mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩)
  have hs := (Nat.primeFactorsList_sorted m).pairwise.sublist (List.dedup_sublist _)
  have hnd := List.nodup_dedup m.primeFactorsList
  unfold refund
  cases he : m.primeFactorsList.dedup with
  | nil => simp [he] at hmem
  | cons p qs =>
    rw [he] at hs hnd hmem
    have hp : p ∈ m.primeFactorsList := List.mem_dedup.mp (he ▸ List.mem_cons_self)
    have hlow := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
    have heq : p = m.minFac := by
      apply le_antisymm _ hlow
      rcases List.mem_cons.mp hmem with h | h
      · exact h.ge
      · exact (List.pairwise_cons.mp hs).1 _ h
    subst p
    have hset : m.primeFactors.erase m.minFac = qs.toFinset := by
      ext q
      have hiff : q ∈ m.primeFactors ↔ q ∈ m.primeFactorsList.dedup :=
        Nat.mem_primeFactors_iff_mem_primeFactorsList.trans List.mem_dedup.symm
      simp only [Finset.mem_erase, hiff, he, List.mem_cons, List.mem_toFinset]
      have hnot := (List.nodup_cons.mp hnd).1
      aesop
    rw [hset, List.sum_toFinset _ (List.nodup_cons.mp hnd).2]

/-- Each distinct larger prime may receive a credit using any smaller
eligible prime and any enclosure of the two scores. The cofactor test alone
makes all these credits fit under the maximal refund, even for repeated
factors in the integer. -/
theorem eligible_refunds_le {m : ℕ} (hm : 1 < m) (J Y : ℝ) (qs : Finset ℕ)
    (first : ℕ → ℕ) (cap : ℕ → ℝ)
    (eligible : ∀ q ∈ qs, (first q).Prime ∧ q.Prime ∧ first q < q ∧ first q * q ∣ m ∧
      (∀ r, r.Prime → r ∣ m / (first q * q) → first q < r) ∧ score (first q) + score q ≤ cap q) :
    (∑ q ∈ qs, max 0 (J - Y - cap q)) ≤ refund J Y m := by
  rw [refund_eq_prime_sum hm]
  have least (q) (hq : q ∈ qs) : m.minFac = first q := by
    obtain ⟨hp, hq', hlt, hd, hc, _⟩ := eligible q hq
    exact (pair_forces_least hp hq' hlt hd hc).1
  have hsubset : qs ⊆ m.primeFactors.erase m.minFac := by
    intro q hq
    obtain ⟨_, hq', hlt, hd, _⟩ := eligible q hq
    rw [Finset.mem_erase, least q hq]
    exact ⟨hlt.ne', hq'.mem_primeFactors ((dvd_mul_left q (first q)).trans hd) (by omega)⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun q _ _ => le_max_left (0:ℝ) (J-Y-(score m.minFac+score q))))
  apply Finset.sum_le_sum
  intro q hq
  rw [least q hq]
  exact max_le_max_left _ (by linarith [(eligible q hq).2.2.2.2.2])

/-- Within each common dyadic box the code keeps its fine-grid lower bound
and adds the positive excess of a coarse lower bound. -/
theorem merge_box_refunds {ι : Type*} (boxes : Finset ι)
    (fine coarse actual : ι → ℝ)
    (hf : ∀ i ∈ boxes, fine i ≤ actual i)
    (hc : ∀ i ∈ boxes, coarse i ≤ actual i) :
    (∑ i ∈ boxes, fine i) + ∑ i ∈ boxes, max 0 (coarse i - fine i)
      ≤ ∑ i ∈ boxes, actual i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => by
    rcases le_total (coarse i) (fine i) with h | h
    · simpa [max_eq_left (sub_nonpos.mpr h)] using hf i hi
    · simpa [max_eq_right (sub_nonneg.mpr h)] using hc i hi

/-- The analytic majorant used by `squares`, before fixed-point rounding.
Here `t = 2^h` is the left endpoint of the binary height cell, while
`N ≥ √X / scale` is the Mertens normalization supplied to the grid. -/
theorem square_grid_majorant {n X t z N scale g Y : ℝ}
    (hnX : n ≤ Real.sqrt X) (ht : 0 < t) (htX : t ≤ X)
    (hz : 2 ≤ z) (hg : 0 ≤ g) (hgy : g ≤ Y) (hnorm : Real.sqrt X ≤ N*scale) :
    g*(2*n/(z-1)+2*X^(1/3:ℝ)) ≤ Y*scale*(N*(4/z+2*t^(-(1/6):ℝ))) := by
  have hX := ht.trans_le htX
  have hs := Real.sqrt_nonneg X
  have hthird : X^(1/3:ℝ) = Real.sqrt X * X^(-(1/6):ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX]
    congr 1
    norm_num
  have hpow := Real.rpow_le_rpow_of_nonpos ht htX (by norm_num : -(1/6:ℝ) ≤ 0)
  have hc : 2/(z-1) ≤ 4/z := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hc' : 2*n/(z-1) ≤ Real.sqrt X * (4/z) := by
    calc
      2*n/(z-1) = n*(2/(z-1)) := by ring
      _ ≤ Real.sqrt X*(4/z) := mul_le_mul hnX hc (div_nonneg (by norm_num) (by linarith)) hs
  have hp' : X^(1/3:ℝ) ≤ Real.sqrt X*t^(-(1/6):ℝ) := by
    rw [hthird]
    exact mul_le_mul_of_nonneg_left hpow hs
  have hu : 2*n/(z-1)+2*X^(1/3:ℝ) ≤ Real.sqrt X*(4/z+2*t^(-(1/6):ℝ)) := by
    linarith only [hc', hp']
  have hz0 : 0 < z := by linarith
  have hδ : 0 ≤ 4/z+2*t^(-(1/6):ℝ) := by positivity
  calc
    _ ≤ g * (Real.sqrt X * (4/z+2*t^(-(1/6):ℝ))) :=
      mul_le_mul_of_nonneg_left hu hg
    _ ≤ Y * ((N*scale) * (4/z+2*t^(-(1/6):ℝ))) :=
      mul_le_mul hgy (mul_le_mul_of_nonneg_right hnorm hδ) (mul_nonneg hs hδ) (hg.trans hgy)
    _ = _ := by ring

/-- On all the C++ height cells both calls of `power` in the square
correction yield one fixed-point unit. The ceiling forming `D` is sound
as soon as `normal` encloses the (normalized) Mertens factor. -/
theorem fixed_square_component {n X t z N scale g Y Q normal D : ℝ}
    (hnX : n ≤ Real.sqrt X) (htX : t ≤ X) (hz : 2 ≤ z)
    (hg : 0 ≤ g) (hgy : g ≤ Y) (hs : 0 ≤ scale) (hnorm : Real.sqrt X ≤ N*scale)
    (hq : 0 < Q) (hqz : Q ≤ z) (hqt : Q^6 ≤ t) (hN : 0 ≤ N)
    (hnormal : Q*N ≤ normal) (hD : 6*normal ≤ D*Q) :
    Q*g*(2*n/(z-1)+2*X^(1/3:ℝ)) ≤ D*Y*scale := by
  have hq6 : 0 < Q^6 := by positivity
  have ht := hq6.trans_le hqt
  have hz0 : 0 < z := by linarith
  have hp : (Q^6)^(-(1/6):ℝ) = Q⁻¹ := by
    calc
      _ = (Q^(6:ℝ))^(-(1/6):ℝ) := by norm_num
      _ = Q^((6:ℝ)*(-(1/6):ℝ)) := (Real.rpow_mul hq.le _ _).symm
      _ = _ := by norm_num [Real.rpow_neg hq.le]
  have hδ₁ : 4/z ≤ 4/Q := by
    rw [div_le_div_iff₀ hz0 hq]
    linarith
  have hδ₂ := Real.rpow_le_rpow_of_nonpos hq6 hqt (by norm_num : -(1/6:ℝ) ≤ 0)
  rw [hp] at hδ₂
  have hδ : 4/z+2*t^(-(1/6):ℝ) ≤ 6/Q := by
    simp only [div_eq_mul_inv] at hδ₁ ⊢
    linarith only [hδ₁, hδ₂]
  have grid : N*(4/z+2*t^(-(1/6):ℝ)) ≤ D/Q := by
    apply le_trans (mul_le_mul_of_nonneg_left hδ hN)
    rw [le_div_iff₀ hq]
    have h6 : 6*N ≤ D := by
      apply le_of_mul_le_mul_left (a := Q) _ hq
      linarith only [hnormal, hD]
    calc
      N*(6/Q)*Q = 6*N := by field_simp
      _ ≤ D := h6
  have hm := square_grid_majorant hnX ht htX hz hg hgy hnorm
  have hys := mul_nonneg (hg.trans hgy) hs
  have hbound := hm.trans (mul_le_mul_of_nonneg_left grid hys)
  have h := mul_le_mul_of_nonneg_left hbound hq.le
  calc
    _ = Q*(g*(2*n/(z-1)+2*X^(1/3:ℝ))) := by ring
    _ ≤ Q*(Y*scale*(D/Q)) := h
    _ = _ := by field_simp

private theorem ceil_multiple (a b : ℕ) (hb : 0 < b) : a ≤ b*((a+b-1)/b) :=
  (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b))

private theorem ceil_400 (a : ℕ) : a ≤ 400*((a+399)/400) := by omega

private theorem cast_ceilings {Q Z N D : ℕ}
    (hn : Q*124*Z ≤ 400*N) (hd : 6*N ≤ D*Q) :
    (Q:ℝ)*(124*Z/400) ≤ N ∧ 6*(N:ℝ) ≤ (D:ℝ)*Q := by
  have hn' : (Q:ℝ)*124*Z ≤ 400*N := by exact_mod_cast hn
  exact ⟨by linarith only [hn'], by exact_mod_cast hd⟩

/-- The exact integer square correction in the checked range of
`verify_weighted_support.cpp`. Of the estimates involving primes this uses
only the bound on the Mertens normalization `hnorm`. -/
theorem height_cell_square_component {n X scale g Y : ℝ} {h : ℕ}
    (hh : 524 ≤ h) (hnX : n ≤ Real.sqrt X) (htX : (2:ℝ)^h ≤ X)
    (hg : 0 ≤ g) (hgy : g ≤ Y) (hs : 0 ≤ scale)
    (hnorm : Real.sqrt X ≤ (124 * (((404*h+500)/1000 : ℕ):ℝ) /400)*scale) :
    let Z := (404*h+500)/1000
    let Q : ℕ := 2^43
    let normal := (Q*124*Z+399)/400
    let D := (6*normal+Q-1)/Q
    (Q:ℝ)*g*(2*n/((2:ℝ)^((Z:ℝ)/4)-1)+2*X^(1/3:ℝ)) ≤ (D:ℝ)*Y*scale := by
  dsimp only
  set Z := (404*h+500)/1000
  set normal := (2^43*124*Z+399)/400
  set D := (6*normal+2^43-1)/2^43
  have hz : 212 ≤ Z := by dsimp [Z]; omega
  have hnormal : (2^43:ℕ)*124*Z ≤ 400*normal := ceil_400 _
  have hD : 6*normal ≤ D*(2^43) := by
    rw [mul_comm D]
    exact ceil_multiple (6*normal) (2^43) (by positivity)
  have hq : (0:ℝ) < 2^43 := by positivity
  have hz' : (2:ℝ)^43 ≤ (2:ℝ)^((Z:ℝ)/4) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hZ' : (212:ℝ) ≤ Z := by exact_mod_cast hz
    norm_num
    linarith
  have ht : ((2:ℝ)^43)^6 ≤ (2:ℝ)^h := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hnormal', hD'⟩ := cast_ceilings hnormal hD
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hnormal' hD'
  have bound := fixed_square_component hnX htX (le_trans (by norm_num : (2:ℝ) ≤ 2^43) hz')
    hg hgy hs hnorm hq hz' ht (by positivity) hnormal' hD'
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using bound

/-- Precisely the two floors in the nonnegative product `best*lambda/unit`
can be discarded in the safe direction. The other terms are signed integers. -/
theorem fixed_point_margin {Q B L : ℕ} {M F D : ℤ} (hQ : 0 < Q) {y g : ℝ}
    (hy : 0 < y) (hL : L*y ≤ Q*g)
    (hm : (0:ℤ) < ((B * L / Q : ℕ) : ℤ) - M - D + F) :
    (0:ℝ) < B*g - M*y - D*y + F*y := by
  have hfloor : ((B*L/Q : ℕ) : ℝ) * Q ≤ (B:ℝ)*L := by
    exact_mod_cast Nat.div_mul_le_self (B*L) Q
  have hprod : ((B*L/Q : ℕ) : ℝ) * y ≤ (B:ℝ) * g := by
    apply le_of_mul_le_mul_left (a := (Q:ℝ)) _ (by exact_mod_cast hQ)
    calc
      (Q:ℝ) * (((B*L/Q : ℕ) : ℝ) * y) = (((B*L/Q : ℕ) : ℝ)*Q)*y := by ring
      _ ≤ ((B:ℝ)*L)*y := mul_le_mul_of_nonneg_right hfloor hy.le
      _ = (B:ℝ)*(L*y) := by ring
      _ ≤ (B:ℝ)*(Q*g) := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ = (Q:ℝ)*((B:ℝ)*g) := by ring
  have hm' : (0:ℝ) < ((B*L/Q : ℕ) : ℝ) - M - D + F := by
    have h : (0:ℝ) < (((((B*L/Q:ℕ):ℤ) - M - D + F):ℤ):ℝ) := Int.cast_pos.mpr hm
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using h
  linarith only [mul_pos hm' hy, hprod]

/-- This conclusion becomes available once the individual C++ estimators are
related to the three actual sums below. `scale = n * V(z)` in the manuscript.
`B, M, F, D` are respectively `best, marked, refund, squares` in units Q;
`L` bounds Q times the normalized initial weight. -/
theorem inSquare_of_components {n : ℕ} (hn : 1 ≤ n)
    (s : Finset ℕ) (w : ℕ → ℝ) {z J Y scale : ℝ}
    (hz : 1 < z) (hy : 0 < Y) (hs : 0 < scale)
    (compat : J - 2*Y ≤ 4*Real.logb 2 z) (hg : 0 ≤ 3*Y-J)
    (height : score (n^2+2*n) ≤ J)
    (hw : ∀ m ∈ s, 0 ≤ w m ∧ w m ≤ 1)
    (inside : ∀ m ∈ s, n^2 < m ∧ m < (n+1)^2)
    (rough : ∀ m ∈ s, ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    {Q B L : ℕ} {M F D : ℤ} (hQ : 0 < Q)
    (hL : (L:ℝ)*Y ≤ (Q:ℝ)*(3*Y-J))
    (base : (B:ℝ)*scale ≤ (Q:ℝ) * ∑ m ∈ s, w m)
    (marks : (Q:ℝ)*(∑ m ∈ s, w m * debit Y m) ≤ (M:ℝ)*Y*scale)
    (pairs : (F:ℝ)*Y*scale ≤ (Q:ℝ)*(∑ m ∈ s, w m * refund J Y m))
    (squares : (Q:ℝ)*(3*Y-J)*(2*n/(z-1)+2*((n^2+2*n : ℕ):ℝ)^(1/3:ℝ))
      ≤ (D:ℝ)*Y*scale)
    (margin : (0:ℤ) < ((B*L/Q:ℕ):ℤ) - M - D + F) : LegendreP2.InSquare n := by
  apply inSquare_of_weight_sum hn s hz compat hg height w
    (fun p q => score p + score q) (fun _ _ => true) hw inside rough
    (fun _ _ _ => le_rfl)
  have ew (m : ℕ) : w m * weight J Y (fun p q => score p + score q) (fun _ _ => true) m =
      w m * (3 * Y - J) - w m * debit Y m + w m * refund J Y m := by
    rw [maximal_weight]
    ring
  simp_rw [ew]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  apply lt_of_mul_lt_mul_left (a := (Q:ℝ)) _ (Nat.cast_nonneg _)
  have pos := fixed_point_margin hQ hy hL margin
  linarith only [mul_pos pos hs, mul_le_mul_of_nonneg_right base hg,
    marks, pairs, squares]

/-- The separate integer outputs of the C++ estimator at its smallest
reported margin (h = 524, offset = 3, width = 1). -/
theorem smallest_cell_arithmetic :
    let Q : ℕ := 2^43
    let B : ℕ := 8783031146122
    let L : ℕ := 8402110277298
    (((B*L/Q : ℕ):ℤ) - 8562126443917 - 395 + 173258053997) = 765060848 ∧
    let normal := (Q*124*212+399)/400
    (6*normal+Q-1)/Q = 395 := by decide +kernel

end LegendreP2.WeightedCertificate
