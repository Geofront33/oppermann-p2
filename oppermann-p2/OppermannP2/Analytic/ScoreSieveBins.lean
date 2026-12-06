import OppermannP2.Analytic.ScoreSieveAverage
import Mathlib.Tactic.Positivity

/-! A finite score grid represents each prime's uniform Euler-product
interval by successive differences of its pass probability. -/

namespace OppermannP2.ScoreSieveAverage

noncomputable section

def grid (cdf : ℕ → ℝ) (size : ℕ) : List (ℤ × ℝ) :=
  (List.range size).map fun k : ℕ => ((k:ℤ), cdf (k+1) - cdf k)

private theorem telescopes (cdf : ℕ → ℝ) (size : ℕ) :
    ((List.range size).map fun k => cdf (k+1) - cdf k).sum = cdf size - cdf 0 := by
  induction size with
  | zero => simp
  | succ size ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp

theorem grid_mass {cdf : ℕ → ℝ} {size : ℕ}
    (zero : cdf 0 = 0) (full : cdf size = 1) : ((grid cdf size).map Prod.snd).sum = 1 := by
  unfold grid
  rw [List.map_map]
  change ((List.range size).map fun k => cdf (k+1) - cdf k).sum = 1
  rw [telescopes, full, zero, sub_zero]

theorem grid_nonneg {cdf : ℕ → ℝ} (mono : Monotone cdf) {size : ℕ}
    {entry : ℤ × ℝ} (mem : entry ∈ grid cdf size) : 0 ≤ entry.2 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  exact sub_nonneg.mpr (mono (Nat.le_succ k))

private theorem grid_prefix (cdf : ℕ → ℝ) (size cap : ℕ) (fits : cap ≤ size) :
    ((List.range size).map fun k => if k < cap then cdf (k+1) - cdf k else 0).sum =
      cdf cap - cdf 0 := by
  induction size with
  | zero => have eq : cap = 0 := Nat.le_zero.mp fits; simp [eq]
  | succ size ih =>
    by_cases before : cap ≤ size
    · rw [List.range_succ, List.map_append, List.sum_append, ih before]
      simp [not_lt_of_ge before]
    · have eq : cap = size+1 := by omega
      subst cap
      have all : ((List.range (size+1)).map fun k =>
          if k < size+1 then cdf (k+1) - cdf k else 0) =
            (List.range (size+1)).map (fun k => cdf (k+1) - cdf k) := by
        apply List.map_congr_left
        intro k mem
        exact ite_eq_left (List.mem_range.mp mem)
      rw [all, telescopes]

theorem passProbability_grid (cdf : ℕ → ℕ → ℝ) (size : ℕ → ℕ) {p cap : ℕ}
    (fits : cap ≤ size p) :
    passProbability (fun q => grid (cdf q) (size q)) cap true p = cdf p cap - cdf p 0 := by
  rw [passProbability_checked, grid, List.map_map]
  change ((List.range (size p)).map fun k : ℕ => if (k:ℤ) < (cap:ℤ) then
    cdf p (k+1) - cdf p k else 0).sum = cdf p cap - cdf p 0
  simpa only [Int.ofNat_lt] using grid_prefix (cdf p) (size p) cap fits

/-- The normalized length above the threshold scale/k in an
Euler-product interval (left, right). -/
def binCDF (left right scale : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (right - max left (min right (scale/(k:ℝ)))) / (right-left)

theorem binCDF_zero (left right scale : ℝ) : binCDF left right scale 0 = 0 := by
  simp [binCDF]

theorem binCDF_nonneg {left right scale : ℝ} (width : left ≤ right) (k : ℕ) :
    0 ≤ binCDF left right scale k := by
  unfold binCDF
  split_ifs with zero
  · exact le_rfl
  · exact div_nonneg
      (sub_nonneg.mpr (max_le width (min_le_left _ _))) (sub_nonneg.mpr width)

theorem binCDF_monotone {left right scale : ℝ} (width : left ≤ right)
    (positive : 0 ≤ scale) : Monotone (binCDF left right scale) := by
  intro a b order
  by_cases zero : a = 0
  · rw [zero, binCDF_zero]
    exact binCDF_nonneg width _
  have pa : (0:ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  have pb : b ≠ 0 := ((Nat.pos_of_ne_zero zero).trans_le order).ne'
  have q : scale / (b:ℝ) ≤ scale / (a:ℝ) :=
    div_le_div_of_nonneg_left positive pa (by exact_mod_cast order)
  simp only [binCDF, ite_eq_right zero, ite_eq_right pb]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (max_le_max_left _ (min_le_min_left _ q)) _) (sub_nonneg.mpr width)

theorem binCDF_full {left right scale : ℝ} {size : ℕ} (width : left < right)
    (positive : 0 < size) (reaches : scale/(size:ℝ) ≤ left) :
    binCDF left right scale size = 1 := by
  rw [binCDF, ite_eq_right positive.ne', max_eq_left ((min_le_right _ _).trans reaches),
    div_self (sub_pos.mpr width).ne']

theorem binCDF_le_one {left right scale : ℝ} (width : left < right) (k : ℕ) :
    binCDF left right scale k ≤ 1 := by
  unfold binCDF
  split_ifs
  · exact zero_le_one
  · exact (div_le_one (sub_pos.mpr width)).mpr (sub_le_sub_left (le_max_left _ _) _)

/-- Every positive-mass score respects the lower cutoff from the large
end of its Euler-product interval. This preserves physical sieve support. -/
theorem bin_grid_support {left right scale : ℝ} {size floorScore : ℕ}
    (width : left < right) (right_pos : 0 < right)
    (lower : (floorScore:ℝ) ≤ scale/right)
    {entry : ℤ × ℝ} (mem : entry ∈ grid (binCDF left right scale) size)
    (positive : 0 < entry.2) : (floorScore:ℤ) ≤ entry.1 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  have window : scale / ((k+1:ℕ):ℝ) < right := by
    by_contra! closed
    have off : binCDF left right scale (k+1) = 0 := by
      rw [binCDF, ite_eq_right (Nat.succ_ne_zero k), min_eq_left closed, max_eq_right width.le,
        sub_self, zero_div]
    have nonpos : binCDF left right scale (k+1) - binCDF left right scale k ≤ 0 := by
      rw [off]
      exact sub_nonpos.mpr (binCDF_nonneg (scale := scale) width.le k)
    exact not_lt_of_ge nonpos positive
  have positiveSucc : 0 < ((k+1:ℕ):ℝ) := by positivity
  have cutoff : scale/right < ((k+1:ℕ):ℝ) :=
    (div_lt_iff₀ right_pos).mpr (((div_lt_iff₀ positiveSucc).mp window).trans_eq (mul_comm _ _))
  have fits : floorScore < k+1 := by exact_mod_cast lower.trans_lt cutoff
  change (floorScore:ℤ) ≤ (k:ℤ)
  exact_mod_cast (Nat.lt_succ_iff.mp fits)

theorem bin_grid_support_upper {left right scale : ℝ} {size : ℕ}
    (width : left < right) (left_pos : 0 < left) (scale_pos : 0 < scale)
    {entry : ℤ × ℝ} (mem : entry ∈ grid (binCDF left right scale) size)
    (positive : 0 < entry.2) : (entry.1:ℝ) < scale/left := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  change ((k:ℤ):ℝ) < scale/left
  rw [Int.cast_natCast]
  by_cases zero : k = 0
  · simpa [zero] using div_pos scale_pos left_pos
  have k_pos : 0 < k := Nat.pos_of_ne_zero zero
  by_contra! closed
  have reaches : scale/(k:ℝ) ≤ left :=
    (div_le_iff₀ (Nat.cast_pos.mpr k_pos)).mpr
      (((div_le_iff₀ left_pos).mp closed).trans_eq (mul_comm _ _))
  have full : binCDF left right scale k = 1 := binCDF_full width k_pos reaches
  have nonpos : binCDF left right scale (k+1) - binCDF left right scale k ≤ 0 := by
    rw [full]
    exact sub_nonpos.mpr (binCDF_le_one width (k+1))
  exact not_lt_of_ge nonpos positive

/-- Disjoint Euler-product intervals put every positive-mass score of a
smaller prime at or below every positive-mass score of a larger one. -/
theorem bin_grid_ordered {left₁ right₁ left₂ right₂ scale : ℝ} {size₁ size₂ : ℕ}
    (width₁ : left₁ < right₁) (width₂ : left₂ < right₂)
    (right₂_pos : 0 < right₂) (order : right₂ ≤ left₁) (scale_pos : 0 < scale)
    {first second : ℤ × ℝ}
    (mem₁ : first ∈ grid (binCDF left₁ right₁ scale) size₁)
    (mem₂ : second ∈ grid (binCDF left₂ right₂ scale) size₂)
    (pos₁ : 0 < first.2) (pos₂ : 0 < second.2) :
    first.1 ≤ second.1 := by
  have upper := bin_grid_support_upper width₁ (right₂_pos.trans_le order) scale_pos mem₁ pos₁
  have translate : scale/left₁ ≤ scale/right₂ :=
    div_le_div_of_nonneg_left scale_pos.le right₂_pos order
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem₁
  change ((k:ℤ):ℝ) < scale/left₁ at upper
  rw [Int.cast_natCast] at upper
  exact bin_grid_support width₂ right₂_pos (upper.le.trans translate) mem₂ pos₂

#print axioms passProbability_grid
#print axioms bin_grid_support
#print axioms bin_grid_ordered

end
end OppermannP2.ScoreSieveAverage
