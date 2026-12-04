import OppermannP2.Analytic.WeightedBrunLags

/-! The D7 reciprocal mode bound with the separated Fourier weights on
both axes. Only the squared coefficient sums enter the outer factor. -/

namespace OppermannP2.WeightedBrunRectangle

open Finset Real LegendreP2.Bilinear BrunLag BrunDifferencing BrunRectangle WeightedBrunLags
open private BrunRectangle.support_translate BrunRectangle.correlation BrunRectangle.correlation_diagonal BrunRectangle.pad from OppermannP2.Analytic.BrunRectangle
open private OppermannP2.reciprocalCorrelation OppermannP2.reciprocal_correlation_bound from OppermannP2.Analytic.ReciprocalRectangle

noncomputable section

private theorem square_sum_le {T P R : ℕ} (hT : 0 < T) (hR : 0 < R) (hRP : R ≤ P)
    (A B : Finset ℕ) (abox : A ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (a b : ℕ → ℂ) {t α β : ℝ} (ht : t ≠ 0) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (pf : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (pb : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, positiveWeight R d ≤ α*R)
    (nf : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*sqrt R)
    (nb : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, negativeWeight R d ≤ β*sqrt R) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖^2 ≤
      ((∑ m ∈ A, ‖a m‖^2) * (∑ u ∈ B, ‖b u‖^2) * ((P+R-1:ℕ):ℝ) / (R:ℝ)) *
        ((T:ℝ) + 8*sqrt F*sqrt ((R:ℝ)/P)*(α*R) +
          ((128/3:ℝ)*T*sqrt P/sqrt F)*(β*sqrt R)) := by
  intro F
  have hP := hR.trans_le hRP
  let padded := BrunRectangle.pad
  let f := shortRow t (padded B b)
  let w (d : ℕ) : ℝ := 1-(d:ℝ)/R
  let c := 4*sqrt F*sqrt ((R:ℝ)/P)
  let e := (64/3:ℝ)*T*sqrt P/sqrt F
  let K (d : ℕ) := c*positiveWeight R d + e*negativeWeight R d
  let normB := ∑ u ∈ B, ‖b u‖^2
  have rPos : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have pPos : (0:ℝ)<P := Nat.cast_pos.mpr hP
  have coeff (d : ℕ) (hd : d ∈ Ico 1 R) : 0 ≤ w d :=
    sub_nonneg.mpr ((div_le_one rPos).mpr (Nat.cast_le.mpr (mem_Ico.mp hd).2.le))
  have diag : lagCorrelation T P f 0 = (T:ℝ)*normB := by
    change lagCorrelation T P (shortRow t (BrunRectangle.pad B b)) 0 = _
    rw [BrunRectangle.support_translate B bbox]
    simp only [Nat.add_zero]
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    rw [ite_eq_left hu,BrunRectangle.correlation_diagonal]
  have pair (u d : ℕ) (hu : u ∈ B) (hd : d ∈ Ico 1 R) (hv : u+d ∈ B) :
      w d * BrunRectangle.correlation T t b u (u+d) ≤ ‖b u‖*‖b (u+d)‖*K d := by
    have low := (mem_Ico.mp (bbox hu)).1
    have high := (mem_Ico.mp (bbox hv)).2.le
    have uv : u < u+d := by have := (mem_Ico.mp hd).1; omega
    have raw := OppermannP2.reciprocal_correlation_bound hT (hP.trans_le low) uv ht b
    have env := dyadic_reciprocal_pair_envelope (t := t) hT hP low high uv ht
    dsimp only at raw env
    have gap : ((u+d:ℕ):ℝ)-(u:ℝ) = (d:ℝ) := by push_cast; ring
    rw [gap] at raw env
    have combined := raw.trans (mul_le_mul_of_nonneg_left env (by positivity))
    change BrunRectangle.correlation T t b u (u+d) ≤
      ‖b u‖*‖b (u+d)‖*(4*sqrt F*sqrt ((d:ℝ)/P) + e/sqrt d) at combined
    refine (mul_le_mul_of_nonneg_left combined (coeff d hd)).trans_eq ?_
    have root : sqrt ((d:ℝ)/P) = sqrt ((R:ℝ)/P)*sqrt ((d:ℝ)/R) := by
      rw [← sqrt_mul (by positivity : 0 ≤ (R:ℝ)/P)]
      congr 1
      field_simp [rPos.ne',pPos.ne']
    unfold K c positiveWeight negativeWeight w
    rw [root]
    ring
  have off : (∑ d ∈ Ico 1 R, w d * lagCorrelation T P f d) ≤
      ∑ u ∈ B, ∑ d ∈ forwardLags B R u, ‖b u‖*‖b (u+d)‖*K d := by
    change (∑ d ∈ Ico 1 R, w d * lagCorrelation T P (shortRow t (BrunRectangle.pad B b)) d) ≤ _
    simp_rw [BrunRectangle.support_translate B bbox, mul_sum, mul_ite_zero]
    rw [sum_comm]
    apply sum_le_sum
    intro u hu
    unfold forwardLags
    rw [sum_filter]
    apply sum_le_sum
    intro d hd
    split_ifs with memNext
    · exact pair u d hu hd memNext
    · rfl
  have kn (d : ℕ) (hd : d ∈ Ico 1 R) : 0 ≤ K d := by
    unfold K positiveWeight negativeWeight
    show 0 ≤ c*(w d*sqrt ((d:ℝ)/R)) + e*(w d/sqrt (d:ℝ))
    exact add_nonneg (mul_nonneg (by dsimp [c]; positivity) (mul_nonneg (coeff d hd) (sqrt_nonneg _)))
      (mul_nonneg (by dsimp [e]; positivity) (div_nonneg (coeff d hd) (sqrt_nonneg _)))
  have fwd (u : ℕ) (hu : u ∈ B) : ∑ d ∈ forwardLags B R u, K d ≤ c*(α*R)+e*(β*sqrt R) := by
    simp only [K,sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (pf u hu) (by dsimp [c]; positivity))
      (mul_le_mul_of_nonneg_left (nf u hu) (by dsimp [e]; positivity))
  have bwd (u : ℕ) (hu : u ∈ B) : ∑ d ∈ backwardLags B R u, K d ≤ c*(α*R)+e*(β*sqrt R) := by
    simp only [K,sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (pb u hu) (by dsimp [c]; positivity))
      (mul_le_mul_of_nonneg_left (nb u hu) (by dsimp [e]; positivity))
  have edges := (mul_le_mul_of_nonneg_left off (by norm_num : (0:ℝ) ≤ 2)).trans
    (norm_lags B R (fun u => ‖b u‖) K kn fwd bwd)
  have base := weighted_differencing T P R hR hRP (padded A a) f
  have row (m : ℕ) : ∑ l ∈ Ico P (2*P), f m l = ∑ l ∈ B, shortRow t b m l := by
    have eq (l : ℕ) : f m l = if l ∈ B then shortRow t b m l else 0 := by
      by_cases hl : l ∈ B <;> simp [f,padded,BrunRectangle.pad,shortRow,hl]
    simp_rw [eq, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr bbox]
  have main :
      (∑ m ∈ Ico T (2*T), padded A a m * ∑ l ∈ Ico P (2*P), f m l) =
        ∑ m ∈ A, a m * ∑ l ∈ B, shortRow t b m l := by
    simp_rw [row,padded,BrunRectangle.pad,ite_zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr abox]
  have normA : (∑ m ∈ Ico T (2*T), ‖padded A a m‖^2) = ∑ m ∈ A, ‖a m‖^2 := by
    have eq (m : ℕ) : ‖padded A a m‖^2 = if m ∈ A then ‖a m‖^2 else 0 := by
      by_cases hm : m ∈ A <;> simp [padded,BrunRectangle.pad,hm]
    simp_rw [eq, ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr abox]
  rw [main,normA,diag] at base
  refine (base.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl edges) (by positivity))).trans_eq ?_
  dsimp only [normB,c,e]
  ring

/-- Sum-of-squares density version of D7 at one nonzero frequency. -/
theorem frequency_bound {T P R : ℕ} (hT : 0 < T) (hR : 0 < R) (hRP : R ≤ P)
    (A B : Finset ℕ) (abox : A ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (a b : ℕ → ℂ) {t α β ρ τ : ℝ} (ht : t ≠ 0) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hA : (∑ m ∈ A, ‖a m‖^2) ≤ τ*T) (hB : (∑ u ∈ B, ‖b u‖^2) ≤ ρ*P)
    (pf : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (pb : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, positiveWeight R d ≤ α*R)
    (nf : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*sqrt R)
    (nb : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, negativeWeight R d ≤ β*sqrt R) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖^2 ≤
      (ρ*τ*(1+(R:ℝ)/P)) * frequencySquare T P R α β F := by
  intro F
  let H := (T:ℝ) + 8*sqrt F*sqrt ((R:ℝ)/P)*(α*R) +
       ((128/3:ℝ)*T*sqrt P/sqrt F)*(β*sqrt R)
  have hp : (0:ℝ)<P := Nat.cast_pos.mpr (hR.trans_le hRP)
  have hr : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have base := square_sum_le hT hR hRP A B abox bbox a b ht hα hβ pf pb nf nb
  change _ ≤ ((∑ m ∈ A, ‖a m‖^2)*(∑ u ∈ B, ‖b u‖^2)*((P+R-1:ℕ):ℝ)/R)*H at base
  refine base.trans ?_
  have len : ((P+R-1:ℕ):ℝ) ≤ (P:ℝ)+R := by exact_mod_cast Nat.sub_le (P+R) 1
  have join := mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (by positivity : 0 ≤ τ*T)
  calc
    _ ≤ ((τ*T)*(ρ*P)*((P:ℝ)+R)/R)*H := by
      refine mul_le_mul_of_nonneg_right ?_ hH
      refine div_le_div_of_nonneg_right (mul_le_mul join len (by positivity) (by positivity)) hr.le
    _ = _ := by
      have hrroot := sqrt_pos.mpr hr
      have square := sq_sqrt hr.le
      dsimp only [frequencySquare,H]
      rw [sqrt_div hp.le]
      field_simp [hp.ne',hr.ne',hrroot.ne',(sqrt_pos.mpr (show 0<F by dsimp [F]; positivity)).ne']
      ring_nf
      rw [square]
      ring

end
end OppermannP2.WeightedBrunRectangle
