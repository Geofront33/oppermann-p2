import LegendreP2.FullScoreAmplitude
import LegendreP2.FullScoreFourier

/-! The finite-tail rectangle estimate, adapted from LegendreP2.FullScoreFloor
with the half-interval lower log cutoff 2490. -/

namespace OppermannP2.TailFloor
open LegendreP2.FullScore LegendreP2.Bilinear Salt.LS Salt.Weil
open scoped BigOperators ComplexConjugate
noncomputable section

private theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simpa [phase] using (phase_difference 0 x).symm

private def box (M L : ℕ) :=
  Finset.Ico M (2*M) ×ˢ Finset.Ico L (2*L)

private def coeff (a b : ℕ → ℂ) (i : ℕ × ℕ) := a i.1*b i.2

private def points (e x : ℝ) (i : ℕ × ℕ) := x/(e*i.1*i.2)

private theorem mode_pos (M L h : ℕ) (e x : ℝ) (a b : ℕ → ℂ) :
    mode (box M L) (coeff a b) (points e x) (h:ℤ) =
      ∑ m ∈ Finset.Ico M (2*M), a m * ∑ l ∈ Finset.Ico L (2*L), shortRow (h*x/e) b m l := by
  simp only [mode,box,Finset.sum_product, coeff,points,Finset.mul_sum,shortRow]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_assoc]
  congr 2
  push_cast
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private theorem mode_neg (M L : ℕ) (k : ℤ) (e x : ℝ) (a b : ℕ → ℂ) :
    mode (box M L) (coeff a b) (points e x) (-k) =
      conj (mode (box M L) (coeff (fun m => conj (a m)) (fun l => conj (b l))) (points e x) k) := by
  simp only [mode,coeff, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Int.cast_neg, neg_mul, phase_neg]

private theorem endpoint {M L : ℕ} {X x : ℝ}
    (hM : L ≤ M) (hL : 0 < L) (hX : 1 ≤ X) (hlog : 2490 ≤ Real.log X)
    (hlarge : 101*boxScale X ((M:ℝ)*L) L M < (M:ℝ)*L)
    (hcap : (M:ℝ)*L ≤ X^(11/20:ℝ))
    (hxlo : X/2 ≤ x) (hxhi : x ≤ 2*X)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ i ∈ box M L, coeff a b i*(sawtooth (points 1 x i):ℂ)‖ ≤
      1.315*Real.log X*boxScale X ((M:ℝ)*L) L M := by
  let D : ℝ := (M:ℝ)*L
  let B := boxScale X D L M
  let N := ⌊D/B⌋₊
  let J := N.log2
  have hXp : 0 < X := by linarith
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hL.trans_le hM
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hB : 0 < B := (scale_geometry hXp (mul_pos hM' hL') hL' hM').1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change 101*B<D at hlarge
  have h101 : 101 ≤ D/B := (le_div_iff₀ hB).mpr hlarge.le
  have hN100 : 100 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hN : 0 < N := by omega
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hjlo : 2^J ≤ N := Nat.log2_self_le hN.ne'
  have hjhi : N ≤ 2*2^J := by
    simpa only [J, pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n := N)).le
  have posmode (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
      (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1)
      (k : ℕ) (hk : 0 < k) (hkb : k ≤ N) :
      ‖mode (box M L) (coeff a b) (points 1 x) (k:ℤ)‖ ≤ 26*B := by
    rw [mode_pos]
    simp only [div_one]
    apply frequency hL hM hXp hxlo hxhi hk _ a b ha hb
    apply (le_div_iff₀ hB).mp
    exact (show (k:ℝ)≤N by exact_mod_cast hkb).trans (Nat.floor_le (div_nonneg hD hB.le))
  have modes (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
      (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1)
      (k : ℤ) (hk : k ≠ 0) (hkb : k.natAbs ≤ N) :
      ‖mode (box M L) (coeff a b) (points 1 x) k‖ ≤ 26*B := by
    cases k with
    | ofNat k =>
      have hz : k ≠ 0 := fun hk0 => hk (by simp [hk0])
      exact posmode a b ha hb k (Nat.pos_of_ne_zero hz) hkb
    | negSucc k =>
      change ‖mode _ _ _ (-((k+1:ℕ):ℤ))‖ ≤ _
      rw [mode_neg,Complex.norm_conj]
      exact posmode _ _ (by simpa only [Complex.norm_conj]) (by simpa only [Complex.norm_conj])
        _ (by omega) hkb
  have hadj : (fun i => (‖coeff a b i‖:ℂ)) =
      coeff (fun m => (‖a m‖:ℂ)) (fun l => (‖b l‖:ℂ)) := by
    funext i; simp [coeff]
  have hsum := discrepancy (box M L) (coeff a b) (points 1 x) hN hjlo hjhi
    (by positivity : 0 ≤ 26*B) (modes a b ha hb) (by
      rw [hadj]
      apply modes
      · simpa only [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using ha
      · simpa only [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using hb)
  have hmass : (∑ i ∈ box M L, ‖coeff a b i‖) ≤ D := by
    calc
      _ ≤ ∑ _i ∈ box M L, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hm,hl⟩ := Finset.mem_product.mp hi
        exact (norm_mul ..).le.trans (mul_le_one₀ (ha _ hm) (norm_nonneg _) (hb _ hl))
      _ = D := by simp [box,D,two_mul]
  have hnle : (N:ℝ) ≤ D/B := Nat.floor_le (div_nonneg hD hB.le)
  have hnr100 : (100:ℝ) ≤ N := by exact_mod_cast hN100
  have hDN : D/(N:ℝ) ≤ 1.01*B := by
    have h : D < ((N:ℝ)+1)*B := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one _)
    rw [div_le_iff₀ hNr]
    nlinarith only [h, mul_le_mul_of_nonneg_right hnr100 hB.le]
  have hNp : (N:ℝ) ≤ X^(13/180:ℝ) := hnle.trans
    (cutoff_power hX (mul_pos hM' hL') hL' hM' rfl hcap)
  have hlogN : Real.log N ≤ (13/180)*Real.log X := by
    simpa [Real.log_rpow hXp] using Real.log_le_log hNr hNp
  have blog : 0.69 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogJ : (J:ℝ) ≤ 0.105*Real.log X := by
    have hpow : (2:ℝ)^J ≤ N := by exact_mod_cast hjlo
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    linarith only [hl,hlogN,mul_le_mul_of_nonneg_left blog (Nat.cast_nonneg J),hlog]
  have hm2 : (∑ i ∈ box M L, ‖coeff a b i‖)/(N:ℝ) ≤ 1.01*B :=
    (div_le_div_of_nonneg_right hmass hNr.le).trans hDN
  have hmain := mul_le_mul_of_nonneg_left (add_le_add_left hlogN 1)
    (by positivity : 0 ≤ (26*B)/3)
  have herr := mul_le_mul (add_le_add_right hlogJ 1) hm2 (by positivity)
    (by linarith : 0 ≤ 1+0.105*Real.log X)
  change _ ≤ 1.315*Real.log X*B
  apply hsum.trans
  calc
    _ ≤ (26*B)/3*(1+(13/180)*Real.log X) +
         5.3*((0.105*Real.log X+1)*(1.01*B) + 2*(26*B)) := by
      apply add_le_add
      · simpa only [add_comm] using hmain
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add_left
        simpa only [mul_div_assoc,add_comm] using herr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hlog hB.le,hB]

private theorem ordered {M L : ℕ} {X u v : ℝ}
    (hM : L ≤ M) (hL : 0 < L) (hX : 1 ≤ X) (hlog : 2490 ≤ Real.log X)
    (hcap : (M:ℝ)*L ≤ X^(11/20:ℝ))
    (hu : X/2 ≤ u ∧ u ≤ 2*X) (hv : X/2 ≤ v ∧ v ≤ 2*X)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ico M (2*M), ∑ l ∈ Finset.Ico L (2*L),
      a m * b l * (remainder u v (1*m*l) : ℂ)‖ ≤
      2.63*Real.log X*boxScale X ((M:ℝ)*L) L M := by
  by_cases hlarge : 101*boxScale X ((M:ℝ)*L) L M < (M:ℝ)*L
  · have bound x (hx : X/2 ≤ x ∧ x ≤ 2*X) := endpoint hM hL hX hlog
      hlarge hcap hx.1 hx.2 a b ha hb
    have heq :
        (∑ m ∈ Finset.Ico M (2*M), ∑ l ∈ Finset.Ico L (2*L),
            a m * b l * (remainder u v (1*m*l):ℂ)) =
        (∑ i ∈ box M L, coeff a b i*(sawtooth (points 1 u i):ℂ)) -
        ∑ i ∈ box M L, coeff a b i*(sawtooth (points 1 v i):ℂ) := by
      rw [← Finset.sum_sub_distrib,box,Finset.sum_product]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro l _
      simp only [points,coeff,← mul_sub,← Complex.ofReal_sub,remainder_eq_fract,sawtooth]
      congr 2; ring
    rw [heq]
    apply (norm_sub_le ..).trans
    linarith only [add_le_add (bound u hu) (bound v hv)]
  · have ht:=trivial_rectangle M L 1 u v a b ha hb
    simp only [Nat.cast_one] at ht
    apply ht.trans
    have mp : 0<(M:ℝ) := by exact_mod_cast hL.trans_le hM
    have lp : 0<(L:ℝ) := by exact_mod_cast hL
    have hB := (scale_geometry (by linarith : 0<X) (mul_pos mp lp) lp mp).1
    exact (le_of_not_gt hlarge).trans (mul_le_mul_of_nonneg_right (by linarith) hB.le)

/-- Actual floor discrepancy for any separated complex coefficient rectangle,
including integer endpoints. The scale uses the shorter and longer sides. -/
theorem floor_rectangle {M N : ℕ} {X u v : ℝ} (hM : 0<M) (hN : 0<N)
    (hX : 1 ≤ X) (hlog : 2490 ≤ Real.log X) (hcap : (M:ℝ)*N ≤ X^(11/20:ℝ))
    (hu : X/2 ≤ u ∧ u ≤ 2*X) (hv : X/2 ≤ v ∧ v ≤ 2*X)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico N (2*N), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ico M (2*M), ∑ l ∈ Finset.Ico N (2*N),
      a m * b l * (remainder u v ((m:ℝ)*l) : ℂ)‖ ≤
      2.63*Real.log X*boxScale X ((M:ℝ)*N) (min M N:ℕ) (max M N:ℕ) := by
  rcases le_total N M with h | h
  · simpa only [min_eq_right h,max_eq_left h,one_mul] using ordered h hN hX hlog hcap hu hv a b ha hb
  · rw [min_eq_left h,max_eq_right h, mul_comm (M:ℝ) (N:ℝ)] at *
    have r := ordered h hM hX hlog hcap hu hv b a hb ha
    rw [Finset.sum_comm]
    simpa only [one_mul,mul_one,mul_comm] using r

end
end OppermannP2.TailFloor
