import LegendreP2.Bilinear

/-! Keep the exact triangular weights when averaging translates of a dyadic row. -/

namespace OppermannP2.BrunDifferencing

open Finset LegendreP2.Bilinear
open scoped BigOperators ComplexConjugate

noncomputable section

/-- For a fixed oriented gap `d`, exactly `R-d` pairs of shifts contribute. -/
theorem card_shift_pairs (R d : ℕ) :
    (((range R) ×ˢ (range R)).filter (fun p : ℕ × ℕ ↦ p.1 + d = p.2)).card = R-d := by
  have hset : ((range (R-d)).image (fun r ↦ (r,r+d))) =
      ((range R) ×ˢ (range R)).filter (fun p : ℕ × ℕ ↦ p.1+d=p.2) := by
    ext p
    simp only [mem_image, mem_range, mem_filter, mem_product, Prod.ext_iff]
    constructor
    · rintro ⟨r, hr, hr₁, hr₂⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨⟨hp₁, hp₂⟩, hsum⟩
      exact ⟨p.1, by omega, rfl, hsum⟩
  rw [← hset, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), card_range]

private theorem sum_positive_shift_gaps (R : ℕ) (H : ℕ → ℝ) :
    (∑ r ∈ range R, ∑ s ∈ (range R).filter (r < ·), H (s-r)) =
      ∑ d ∈ Ico 1 R, ((R-d : ℕ) : ℝ) * H d := by
  have row (r : ℕ) (hr : r ∈ range R) :
      (∑ s ∈ (range R).filter (r < ·), H (s-r)) =
        ∑ d ∈ Ico 1 R, if r+d < R then H d else 0 := by
    have hr' := mem_range.mp hr
    have h₁ : (range R).filter (r < ·) = Ico (1+r) R := by
      ext s
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    have h₂ : (Ico 1 R).filter (fun d ↦ r+d < R) = Ico 1 (R-r) := by
      ext d
      simp only [mem_filter, mem_Ico]
      omega
    rw [h₁, ← sum_filter, h₂]
    have he : Ico (1+r) R = Ico (1+r) (R-r+r) := by rw [Nat.sub_add_cancel hr'.le]
    rw [he, ← sum_Ico_add']
    apply sum_congr rfl
    intro d _
    simp
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  have hsub : (range R).filter (fun r ↦ r+d < R) = range (R-d) := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  rw [hsub, sum_const, card_range, nsmul_eq_mul]

private theorem weighted_pair_sum (R : ℕ) (F : ℕ → ℕ → ℝ) (H : ℕ → ℝ)
    (symm : ∀ r s, F r s = F s r)
    (ordered : ∀ r s, r ≤ s → s < R → F r s = H (s-r)) :
    (∑ r ∈ range R, ∑ s ∈ range R, F r s) =
      (R:ℝ) * H 0 + 2 * ∑ d ∈ Ico 1 R, ((R-d : ℕ) : ℝ) * H d := by
  let diag := fun r s ↦ if r = s then F r s else 0
  let upper := fun r s ↦ if r < s then F r s else 0
  have split (r s : ℕ) : F r s = diag r s + upper r s + upper s r := by
    rcases lt_trichotomy r s with hrs | rfl | hrs
    · simp [diag, upper, hrs, hrs.ne, hrs.asymm]
    · simp [diag, upper]
    · simp [diag, upper, hrs, hrs.ne', hrs.asymm, symm r s]
  have diagonal (r : ℕ) (hr : r ∈ range R) : ∑ s ∈ range R, diag r s = H 0 := by
    simp [diag, hr, ordered r r le_rfl (mem_range.mp hr)]
  have half : (∑ r ∈ range R, ∑ s ∈ range R, upper r s) =
      ∑ d ∈ Ico 1 R, ((R-d : ℕ) : ℝ) * H d := by
    rw [← sum_positive_shift_gaps]
    apply sum_congr rfl
    intro r _
    simp only [upper, ← sum_filter]
    exact sum_congr rfl fun s hs ↦ ordered r s (mem_filter.mp hs).2.le (mem_range.mp (mem_filter.mp hs).1)
  calc
    _ = ∑ r ∈ range R, ∑ s ∈ range R, (diag r s + upper r s + upper s r) :=
      sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ split r s
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_congr rfl diagonal, sum_const, card_range, nsmul_eq_mul, half,
        sum_comm (f := fun r s ↦ upper s r), half]
      ring

/-- The real correlation between positions `j` and `j+d` in the short axis.
The long-axis sum remains inside each correlation. -/
def lagCorrelation (M L : ℕ) (f : ℕ → ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ j ∈ Ico L (2*L-d), ∑ m ∈ Ico M (2*M), (f m j * conj (f m (j+d))).re

private def shiftCorrelation (M L R : ℕ) (f : ℕ → ℕ → ℂ) (r s : ℕ) : ℝ :=
  ∑ j ∈ Ico (L+1-R) (2*L), ∑ m ∈ Ico M (2*M),
    (extendShort L f m (j+r) * conj (extendShort L f m (j+s))).re

private theorem shift_comm (M L R : ℕ) (f : ℕ → ℕ → ℂ) (r s : ℕ) :
    shiftCorrelation M L R f r s = shiftCorrelation M L R f s r := by
  unfold shiftCorrelation
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro m _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem shift_eq_lag {M L R r s : ℕ} (f : ℕ → ℕ → ℂ) (hRL : R ≤ L)
    (hrs : r ≤ s) (hs : s < R) :
    shiftCorrelation M L R f r s = lagCorrelation M L f (s-r) := by
  let H (j : ℕ) := ∑ m ∈ Ico M (2*M),
    (extendShort L f m j * conj (extendShort L f m (j+(s-r)))).re
  have translated : shiftCorrelation M L R f r s = ∑ j ∈ Ico L (2*L-(s-r)), H j := by
    unfold shiftCorrelation
    have hshift (j : ℕ) : j+s = (j+r)+(s-r) := by omega
    simp_rw [hshift]
    change (∑ j ∈ Ico (L+1-R) (2*L), H (j+r)) = _
    rw [sum_Ico_add']
    symm
    apply sum_subset (Ico_subset_Ico (by omega) (by omega))
    intro j _ hnot
    apply sum_eq_zero
    intro m _
    by_cases h : j ∈ Ico L (2*L)
    · have hd : j+(s-r) ∉ Ico L (2*L) := by
        simp only [mem_Ico] at h hnot ⊢
        omega
      simp only [extendShort, ite_eq_right hd, map_zero, mul_zero, Complex.zero_re]
    · simp only [extendShort, ite_eq_right h, zero_mul, Complex.zero_re]
  rw [translated]
  apply sum_congr rfl
  intro j hj
  have hj₁ : j ∈ Ico L (2*L) := by simp only [mem_Ico] at hj ⊢; omega
  have hj₂ : j+(s-r) ∈ Ico L (2*L) := by simp only [mem_Ico] at hj ⊢; omega
  simp only [H, extendShort, ite_eq_left hj₁, ite_eq_left hj₂]

/-- Dyadic differencing with both the exact support length and the triangular
lag weight `1-d/R`. No sign assumption on the individual correlations is needed. -/
theorem weighted_differencing (M L R : ℕ) (hR : 1 ≤ R) (hRL : R ≤ L)
    (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ) :
    ‖∑ m ∈ Ico M (2*M), a m * ∑ l ∈ Ico L (2*L), f m l‖^2 ≤
      ((∑ m ∈ Ico M (2*M), ‖a m‖^2) * (L+R-1:ℕ) / (R:ℝ)) *
        (lagCorrelation M L f 0 +
          2 * ∑ d ∈ Ico 1 R, (1 - (d:ℝ)/R) * lagCorrelation M L f d) := by
  let S := ∑ m ∈ Ico M (2*M), a m * ∑ l ∈ Ico L (2*L), f m l
  let A := (∑ m ∈ Ico M (2*M), ‖a m‖^2) * ((L+R-1:ℕ) : ℝ)
  let H := lagCorrelation M L f
  have h := differencing M L R hR hRL a f
  change (R:ℝ)^2 * ‖S‖^2 ≤
    A * ∑ r ∈ range R, ∑ s ∈ range R, shiftCorrelation M L R f r s at h
  rw [weighted_pair_sum R _ H (shift_comm M L R f) (fun _ _ ↦ shift_eq_lag f hRL)] at h
  have Rp : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have weights : (∑ d ∈ Ico 1 R, ((R-d:ℕ):ℝ) * H d) =
        (R:ℝ) * ∑ d ∈ Ico 1 R, (1 - (d:ℝ)/R) * H d := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [Nat.cast_sub (mem_Ico.mp hd).2.le]
    field_simp [Rp.ne']
  rw [weights] at h
  change ‖S‖^2 ≤ A / R * (H 0 + 2 * ∑ d ∈ Ico 1 R, (1 - (d:ℝ)/R) * H d)
  have factored :
      A * ((R:ℝ) * H 0 + 2 * ((R:ℝ) * ∑ d ∈ Ico 1 R, (1 - (d:ℝ)/R) * H d)) =
        (R:ℝ)^2 * (A / R * (H 0 + 2 * ∑ d ∈ Ico 1 R, (1 - (d:ℝ)/R) * H d)) := by
    field_simp [Rp.ne']
  rw [factored] at h
  exact le_of_mul_le_mul_left h (by positivity)

end

end OppermannP2.BrunDifferencing
