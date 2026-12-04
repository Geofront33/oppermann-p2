import OppermannP2.Analytic.BrunDifferencing
import OppermannP2.Analytic.BrunLagDyadic
import OppermannP2.Analytic.ReciprocalRectangle

/-! The one-frequency reciprocal rectangle bound in truncated D7 differencing. -/

namespace OppermannP2.BrunRectangle

open Finset LegendreP2.Bilinear BrunLag BrunDifferencing
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Positive gaps from the fixed initial member `u` to the short-axis support. -/
def forwardLags (B : Finset ℕ) (R u : ℕ) : Finset ℕ :=
  (Ico 1 R).filter (fun d ↦ u+d ∈ B)

private def pad (S : Finset ℕ) (g : ℕ → ℂ) (x : ℕ) : ℂ :=
  if x ∈ S then g x else 0

private def correlation (T : ℕ) (t : ℝ) (b : ℕ → ℂ) (u v : ℕ) : ℝ :=
  ∑ m ∈ Ico T (2*T), (shortRow t b m u * conj (shortRow t b m v)).re

private theorem correlation_diagonal (T : ℕ) (t : ℝ) (b : ℕ → ℂ) (u : ℕ) :
    correlation T t b u u = (T:ℝ) * ‖b u‖^2 := by
  have one (m : ℕ) :
      (shortRow t b m u * conj (shortRow t b m u)).re = ‖b u‖^2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      shortRow, norm_mul, phase_norm, mul_one]
  simp [correlation, one, sum_const, nsmul_eq_mul, show 2*T-T=T by omega]

private theorem correlation_positive_lag {T P u v : ℕ}
    (hT : 0 < T) (hP : 0 < P) (hu : P ≤ u) (hv : v ≤ 2*P) (huv : u < v)
    (b : ℕ → ℂ) (hbu : ‖b u‖ ≤ 1) (hbv : ‖b v‖ ≤ 1) {t : ℝ} (ht : t ≠ 0) :
    let F := |t| / ((T:ℝ)*P)
    let d := (v:ℝ)-u
    correlation T t b u v ≤ 4*Real.sqrt F*Real.sqrt (d/P) +
      ((64/3:ℝ)*T*Real.sqrt P/Real.sqrt F)/Real.sqrt d := by
  intro F d
  unfold correlation
  rw [← Complex.re_sum]
  have eqn : (∑ m ∈ Ico T (2*T), shortRow t b m u * conj (shortRow t b m v)) =
      (b u * conj (b v)) * innerSum T (t*d/((u:ℝ)*v)) := by
    unfold innerSum
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    have hm0 : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hT.trans_le (mem_Ico.mp hm).1)).ne'
    have hu0 : (u:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hP.trans_le hu)).ne'
    have hv0 : (v:ℝ) ≠ 0 := (Nat.cast_pos.mpr ((hP.trans_le hu).trans huv)).ne'
    have ed : (u:ℝ)+d=v := by dsimp [d]; ring
    have ph := reciprocal_phase_difference (t:=t) hm0 hu0 (show (u:ℝ)+d ≠ 0 by rwa [ed])
    rw [ed] at ph
    simp only [shortRow, map_mul]
    calc
      _ = (b u * conj (b v)) * (phase (t/((m:ℝ)*u)) * conj (phase (t/((m:ℝ)*v)))) := by ring
      _ = _ := by rw [ph]
  rw [eqn]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have hb : ‖b u‖ * ‖b v‖ ≤ 1 := by
    simpa using mul_le_mul hbu hbv (norm_nonneg (b v)) zero_le_one
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans
    (dyadic_reciprocal_pair_bound hT hP hu hv huv ht)

private theorem support_translate {T P d : ℕ} (B : Finset ℕ) (box : B ⊆ Ico P (2*P))
    (t : ℝ) (b : ℕ → ℂ) :
    lagCorrelation T P (shortRow t (pad B b)) d =
      ∑ u ∈ B, if u+d ∈ B then correlation T t b u (u+d) else 0 := by
  classical
  let f := fun u ↦ correlation T t b u (u+d)
  have hset : (Ico P (2*P-d)).filter (fun u ↦ u ∈ B ∧ u+d ∈ B) =
      B.filter (fun u ↦ u+d ∈ B) := by
    ext u
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · rintro ⟨hu, hv⟩
      have hu' := mem_Ico.mp (box hu)
      have hv' := mem_Ico.mp (box hv)
      exact ⟨⟨hu'.1, by omega⟩, hu, hv⟩
  change (∑ u ∈ Ico P (2*P-d), correlation T t (pad B b) u (u+d)) =
    ∑ u ∈ B, if u+d ∈ B then f u else 0
  calc
    _ = ∑ u ∈ Ico P (2*P-d), if u ∈ B ∧ u+d ∈ B then f u else 0 := by
      apply sum_congr rfl
      intro u _
      by_cases hu : u ∈ B <;> by_cases hv : u+d ∈ B
      all_goals simp [f, correlation, shortRow, pad, hu, hv]
    _ = _ := by rw [← sum_filter, hset, sum_filter]

private theorem diagonal_le {T P : ℕ} (B : Finset ℕ) (box : B ⊆ Ico P (2*P))
    (t : ℝ) (b : ℕ → ℂ) (bb : ∀ u ∈ B, ‖b u‖ ≤ 1) :
    lagCorrelation T P (shortRow t (pad B b)) 0 ≤ (B.card:ℝ)*T := by
  rw [support_translate B box]
  calc
    _ ≤ ∑ _u ∈ B, (T:ℝ) := by
      apply sum_le_sum
      intro u hu
      have h : ‖b u‖^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (bb u hu) 2
      simpa only [Nat.add_zero, ite_eq_left hu, correlation_diagonal, one_pow, mul_one] using
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg T)
    _ = _ := by simp

private theorem off_diagonal_le {T P d : ℕ} (hT : 0 < T) (hP : 0 < P) (hd : 0 < d)
    (B : Finset ℕ) (box : B ⊆ Ico P (2*P))
    (b : ℕ → ℂ) (bb : ∀ u ∈ B, ‖b u‖ ≤ 1) {t : ℝ} (ht : t ≠ 0) :
    let F := |t|/((T:ℝ)*P)
    lagCorrelation T P (shortRow t (pad B b)) d ≤
      ∑ u ∈ B, if u+d ∈ B then
        4*Real.sqrt F*Real.sqrt ((d:ℝ)/P) + ((64/3:ℝ)*T*Real.sqrt P/Real.sqrt F)/Real.sqrt d
      else 0 := by
  intro F
  rw [support_translate B box]
  apply sum_le_sum
  intro u hu
  split_ifs with hv
  · have hp := correlation_positive_lag hT hP (mem_Ico.mp (box hu)).1
      (mem_Ico.mp (box hv)).2.le (by omega : u < u+d) b (bb u hu) (bb _ hv) ht
    have eqd : ((u+d:ℕ):ℝ)-(u:ℝ)=(d:ℝ) := by push_cast; ring
    dsimp only at hp
    rwa [eqd] at hp
  · rfl

private theorem sum_weighted_lags_le {T P R : ℕ} (hT : 0 < T) (hP : 0 < P) (hR : 0 < R)
    (B : Finset ℕ) (box : B ⊆ Ico P (2*P)) (b : ℕ → ℂ)
    (bb : ∀ u ∈ B, ‖b u‖ ≤ 1) {t α β : ℝ} (ht : t ≠ 0)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let F := |t|/((T:ℝ)*P)
    (∑ d ∈ Ico 1 R, (1 - (d:ℝ)/R) * lagCorrelation T P (shortRow t (pad B b)) d) ≤
      (B.card:ℝ) * (4*Real.sqrt F*Real.sqrt ((R:ℝ)/P)*(α*R) +
        ((64/3:ℝ)*T*Real.sqrt P/Real.sqrt F)*(β*Real.sqrt R)) := by
  intro F
  let A := 4*Real.sqrt F*Real.sqrt ((R:ℝ)/P)
  let C := (64/3:ℝ)*T*Real.sqrt P/Real.sqrt F
  let W (d : ℕ) : ℝ := 1 - (d:ℝ)/R
  let G (d : ℕ) : ℝ := 4*Real.sqrt F*Real.sqrt ((d:ℝ)/P) + C/Real.sqrt d
  have Rp : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have Pp : (0:ℝ)<P := Nat.cast_pos.mpr hP
  have Wx {d : ℕ} (hd : d ∈ Ico 1 R) : 0 ≤ W d := by
    exact sub_nonneg.mpr ((div_le_one Rp).mpr (Nat.cast_le.mpr (mem_Ico.mp hd).2.le))
  have split (d : ℕ) : W d * G d = A * positiveWeight R d + C * negativeWeight R d := by
    have hmul : (R:ℝ)/P * ((d:ℝ)/R) = (d:ℝ)/P := by field_simp [Rp.ne', Pp.ne']
    have hroot : Real.sqrt ((d:ℝ)/P) = Real.sqrt ((R:ℝ)/P) * Real.sqrt ((d:ℝ)/R) := by
      rw [← Real.sqrt_mul (by positivity : (0:ℝ)≤ (R:ℝ)/P), hmul]
    dsimp [W, G, A, positiveWeight, negativeWeight]
    rw [hroot]
    ring
  calc
    _ ≤ ∑ d ∈ Ico 1 R, W d * ∑ u ∈ B, if u+d ∈ B then G d else 0 := by
      exact sum_le_sum (fun d hd ↦ mul_le_mul_of_nonneg_left
        (off_diagonal_le hT hP (mem_Ico.mp hd).1 B box b bb ht) (Wx hd))
    _ = ∑ u ∈ B, ∑ d ∈ forwardLags B R u, W d * G d := by
      simp_rw [mul_sum, mul_ite_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [forwardLags, sum_filter]
    _ ≤ ∑ _u ∈ B, (A*(α*R)+C*(β*Real.sqrt R)) := by
      apply sum_le_sum
      intro u hu
      simp only [split, sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hpos u hu) (by dsimp [A]; positivity))
        (mul_le_mul_of_nonneg_left (hneg u hu) (by dsimp [C]; positivity))
    _ = _ := by simp only [sum_const, nsmul_eq_mul, A, C]

/-- The square of the reciprocal sum for one nonzero frequency. The two lag
budgets are normalized by `R` and `√R` as in the journal's D7. -/
theorem truncated_reciprocal_rectangle_square {T P R : ℕ} (hT : 0 < T) (hR : 0 < R)
    (hRP : R ≤ P) (A B : Finset ℕ) (abox : A ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (a b : ℕ → ℂ) (ba : ∀ m ∈ A, ‖a m‖ ≤ 1) (bb : ∀ u ∈ B, ‖b u‖ ≤ 1)
    {t α β : ℝ} (ht : t ≠ 0) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖^2 ≤
      ((A.card:ℝ) * (B.card:ℝ) * ((P+R-1:ℕ):ℝ) / (R:ℝ)) *
        ((T:ℝ) + 8*Real.sqrt F*Real.sqrt ((R:ℝ)/P)*(α*R) +
          ((128/3:ℝ)*T*Real.sqrt P/Real.sqrt F)*(β*Real.sqrt R)) := by
  intro F
  have hP : 0 < P := hR.trans_le hRP
  let f := shortRow t (pad B b)
  have h := weighted_differencing T P R hR hRP (pad A a) f
  have row (m : ℕ) : ∑ l ∈ Ico P (2*P), f m l = ∑ l ∈ B, shortRow t b m l := by
    have eq (l : ℕ) : f m l = if l ∈ B then shortRow t b m l else 0 := by
      by_cases hl : l ∈ B <;> simp [f, pad, shortRow, hl]
    simp_rw [eq, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr bbox]
  have main :
      (∑ m ∈ Ico T (2*T), pad A a m * ∑ l ∈ Ico P (2*P), f m l) =
        ∑ m ∈ A, a m * ∑ l ∈ B, shortRow t b m l := by
    simp_rw [row, pad, ite_zero_mul, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr abox]
  have normA : (∑ m ∈ Ico T (2*T), ‖pad A a m‖^2) ≤ (A.card:ℝ) := by
    have eq (m : ℕ) : ‖pad A a m‖^2 = if m ∈ A then ‖a m‖^2 else 0 := by
      by_cases hm : m ∈ A <;> simp [pad, hm]
    simp_rw [eq, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr abox]
    simpa using sum_le_sum (s := A) (fun m hm ↦
      pow_le_pow_left₀ (norm_nonneg _) (ba m hm) 2)
  rw [main] at h
  have he := add_le_add (diagonal_le (T:=T) B bbox t b bb)
    (mul_le_mul_of_nonneg_left (sum_weighted_lags_le hT hP hR B bbox b bb ht hpos hneg)
      (by norm_num : (0:ℝ) ≤ 2))
  have hc : 0 ≤ ((P+R-1:ℕ):ℝ)/(R:ℝ) := by positivity
  have normA' := mul_le_mul_of_nonneg_right normA hc
  have right_nonneg :
      0 ≤ (B.card:ℝ)*T + 2*((B.card:ℝ) *
        (4 * Real.sqrt F * Real.sqrt ((R:ℝ)/P) * (α * R) +
          ((64/3:ℝ)*T*Real.sqrt P/Real.sqrt F)*(β*Real.sqrt R))) := by positivity
  rw [mul_div_assoc] at h
  refine h.trans ?_
  refine ((mul_le_mul_of_nonneg_left he (by positivity)).trans
    (mul_le_mul_of_nonneg_right normA' right_nonneg)).trans_eq ?_
  ring

private theorem forward_subset {B : Finset ℕ} {R u : ℕ} :
    forwardLags B R u ⊆ Ico 1 R :=
  filter_subset _ _

private theorem forward_subset_closed {B : Finset ℕ} {R u : ℕ} :
    forwardLags B R u ⊆ Icc 1 R := fun _ hd ↦
  let ⟨lo, hi⟩ := mem_Ico.mp (forward_subset hd)
  mem_Icc.mpr ⟨lo, hi.le⟩

/-- The integer-axis lag budgets for use with the truncated rectangle. -/
theorem ordinary_lag_budgets {B : Finset ℕ} {R u : ℕ} (hR : 0 < R) :
    (∑ d ∈ forwardLags B R u, positiveWeight R d) ≤ (4/15:ℝ)*R ∧
    (∑ d ∈ forwardLags B R u, negativeWeight R d) ≤ (4/3:ℝ)*Real.sqrt R := by
  have rpos : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have num {d : ℕ} (hd : d ≤ R) : 0 ≤ 1 - (d:ℝ)/R :=
    sub_nonneg.mpr ((div_le_one rpos).mpr (Nat.cast_le.mpr hd))
  constructor
  · have sub := sum_le_sum_of_subset_of_nonneg (forward_subset (B:=B) (R:=R) (u:=u))
      (f := fun d : ℕ ↦ positiveWeight R d)
      (fun d hd _ ↦ mul_nonneg (num (mem_Ico.mp hd).2.le) (Real.sqrt_nonneg _))
    exact sub.trans (sum_positive_weight_le hR)
  · have sub := sum_le_sum_of_subset_of_nonneg (forward_subset_closed (B:=B) (R:=R) (u:=u))
      (f := fun d : ℕ ↦ negativeWeight R d)
      (fun d hd _ ↦ div_nonneg (num (mem_Icc.mp hd).2) (Real.sqrt_nonneg _))
    exact sub.trans (sum_negative_weight_le (S:=0) (Nat.zero_le R) hR)

/-- The two prime-axis lag budgets on a dyadic box, with the original D7
coefficients and a prime-counting proof via Selberg weights. -/
theorem prime_lag_budgets {B : Finset ℕ} {p j u : ℕ}
    (hp : 2 ≤ p) (hj : 1 ≤ j) (hjp : j ≤ p) (hmax : j ≤ 4096)
    (box : B ⊆ Ico (2^p) (2*2^p)) (prime : ∀ q ∈ B, q.Prime) (hu : u ∈ B) :
    (∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d) ≤
      (originalPositive j:ℝ) * ((2^j:ℕ):ℝ) ∧
    (∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d) ≤
      min (4/3) ((2:ℝ)^(-(j:ℝ)/8) + 1600/(207*(j:ℝ))) * Real.sqrt ((2^j:ℕ):ℝ) := by
  have large {q : ℕ} (hq : q ∈ B) : (2:ℕ)^j < q :=
    prime_above_shift_of_dyadic_box hp hjp (prime q hq) (mem_Ico.mp (box hq)).1
  have htwo : 2 ≤ (2:ℕ)^j := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
  exact dyadic_prime_lags_original_factors hj hmax (prime u hu) (ne_of_gt (htwo.trans_lt (large hu)))
    forward_subset_closed
    (Or.inl (fun d hd ↦
      let hv := (mem_filter.mp hd).2
      ⟨prime (u+d) hv, large hv⟩))

/-- The one-frequency quadratic shape of D7 before the tent Fourier
majorant is summed. Its three terms retain the separation in `√F`. -/
def frequencySquare (T P R α β F : ℝ) : ℝ :=
  (T*P)^2/R + (8*α*T*P^2*Real.sqrt (R/P))*Real.sqrt F +
    ((128/3:ℝ)*β*(T*P)^2*Real.sqrt (P/R))/Real.sqrt F

/-- Density normalization of the truncated reciprocal rectangle. Here
`ρ` is the density on the differenced axis and `τ` the other density. -/
theorem truncated_reciprocal_rectangle_density {T P R : ℕ} (hT : 0 < T) (hR : 0 < R)
    (hRP : R ≤ P) (A B : Finset ℕ) (abox : A ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (a b : ℕ → ℂ) (ba : ∀ m ∈ A, ‖a m‖ ≤ 1) (bb : ∀ u ∈ B, ‖b u‖ ≤ 1)
    {t α β ρ τ : ℝ} (ht : t ≠ 0) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hA : (A.card:ℝ) ≤ τ*T) (hB : (B.card:ℝ) ≤ ρ*P)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖^2 ≤
      (ρ*τ*(1+(R:ℝ)/P)) * frequencySquare T P R α β F := by
  intro F
  let H := (T:ℝ) + 8*Real.sqrt F*Real.sqrt ((R:ℝ)/P)*(α*R) +
       ((128/3:ℝ)*T*Real.sqrt P/Real.sqrt F)*(β*Real.sqrt R)
  have hp : (0:ℝ)<P := Nat.cast_pos.mpr (hR.trans_le hRP)
  have hr : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have base := truncated_reciprocal_rectangle_square hT hR hRP A B abox bbox a b ba bb
    ht ha hb hpos hneg
  change _ ≤ ((A.card:ℝ)*(B.card:ℝ)*((P+R-1:ℕ):ℝ)/R)*H at base
  refine base.trans ?_
  have len : ((P+R-1:ℕ):ℝ) ≤ (P:ℝ)+R := by exact_mod_cast Nat.sub_le (P+R) 1
  have join : (A.card:ℝ)*(B.card:ℝ) ≤ (τ*T)*(ρ*P) :=
    mul_le_mul hA hB (Nat.cast_nonneg B.card) (by positivity)
  calc
    _ ≤ ((τ*T)*(ρ*P)*((P:ℝ)+R)/R)*H := by
      refine mul_le_mul_of_nonneg_right ?_ hH
      refine div_le_div_of_nonneg_right (mul_le_mul join len (by positivity) (by positivity)) hr.le
    _ = _ := by
      have hrroot := Real.sqrt_pos.mpr hr
      have square := Real.sq_sqrt hr.le
      dsimp only [frequencySquare, H]
      rw [Real.sqrt_div hp.le]
      field_simp [hp.ne', hr.ne', hrroot.ne', (Real.sqrt_pos.mpr (show 0<F by dsimp [F]; positivity)).ne']
      ring_nf
      rw [square]
      ring


end

end OppermannP2.BrunRectangle
