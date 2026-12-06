import OppermannP2.Analytic.ScoreSieveDyadicBudget

namespace OppermannP2.ScoreSieveDyadicBudget

open Finset Real LegendreP2.FullScore
open private sum_fibres fibre inj_degree from LegendreP2.FullScoreBoxes

noncomputable section

private theorem dyadic_rpow (d : ℕ) (a : ℝ) :
    ((2 : ℝ) ^ d) ^ a = (2 ^ a) ^ d := by
  rw [← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

theorem min_axis_le_sqrt_area (k : Cell) : min (row k) (col k) ≤ sqrt (area k) := by
  have hm : 0 ≤ min (row k) (col k) := by unfold row col; positivity
  apply (le_sqrt hm (by unfold area; positivity)).mpr
  rw [sq, area_eq]
  exact mul_le_mul (min_le_left ..) (min_le_right ..) hm (by unfold row; positivity)

theorem reciprocal_point {X : ℝ} (xp : 0 < X) {K : Finset Cell} (g : Footprint X K)
    {k : Cell} (hk : k ∈ K) : reciprocalScale X k ≤ X ^ reciprocalExponent := by
  unfold reciprocalScale
  have h : area k ^ 3 * min (row k) (col k) ≤ (X ^ gross) ^ 3 * sqrt (X ^ gross) :=
    mul_le_mul (pow_le_pow_left₀ (by unfold area; positivity) (g.total k hk) 3)
      ((min_axis_le_sqrt_area k).trans (sqrt_le_sqrt (g.total k hk)))
      (by unfold row col; positivity) (by positivity)
  refine (sqrt_le_sqrt (div_le_div_of_nonneg_right h xp.le)).trans_eq ?_
  rw [sqrt_eq_rpow, sqrt_eq_rpow (X ^ gross), ← rpow_mul xp.le, ← rpow_mul_natCast xp.le,
    ← rpow_add xp]
  nth_rw 2 [← rpow_one X]
  rw [← rpow_sub xp, ← rpow_mul xp.le]
  congr 1
  norm_num

theorem row_point {X : ℝ} (xp : 0 < X) {K : Finset Cell} (g : Footprint X K)
    {k : Cell} (hk : k ∈ K) : sqrt (area k * row k) ≤ X ^ rowExponent := by
  refine (sqrt_le_sqrt (mul_le_mul (g.total k hk) (g.rowCap k hk)
    (by unfold row; positivity) (by positivity))).trans_eq ?_
  rw [← rpow_add xp, sqrt_eq_rpow, ← rpow_mul xp.le]
  congr 1
  norm_num

private theorem root4 : (1.1892 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem root7_8 : (1.834 : ℝ) ≤ 2 ^ (7 / 8 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
  rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem one_axis_reciprocal_sum {X : ℝ} (xp : 0 < X) (K : Finset Cell)
    (ht : ∀ k ∈ K, area k ≤ X ^ gross) (hm : ∀ k ∈ K, row k ≤ sqrt (area k)) :
    (∑ k ∈ K, (area k ^ 3 * row k / X) ^ (1 / 4 : ℝ)) ≤ 14.5 * X ^ (reciprocalExponent / 2) := by
  let q : ℝ := 2 ^ (1 / 4 : ℝ)
  let v : ℝ := 2 ^ (7 / 8 : ℝ)
  let c : ℝ := X ^ (-(1 / 4) : ℝ)
  have hq : 1 < q := by dsimp [q]; linarith only [root4]
  have hv : 1 < v := by dsimp [v]; linarith only [root7_8]
  have cq : q ≤ 6.30 * (q - 1) := by dsimp [q]; linarith only [root4]
  have cv : v ≤ 2.20 * (v - 1) := by dsimp [v]; linarith only [root7_8]
  have hc : 0 ≤ c := rpow_nonneg xp.le _
  have atom (a d : ℕ) : (((2 : ℝ) ^ d) ^ 3 * 2 ^ a / X) ^ (1 / 4 : ℝ) =
      ((((2 : ℝ) ^ d) ^ 3 / X) ^ (1 / 4 : ℝ)) * q ^ a := by
    dsimp only [q]
    rw [← div_mul_eq_mul_div, mul_rpow (by positivity) (by positivity), dyadic_rpow]
  simp only [area, row]
  rw [sum_fibres K degree inj_degree (fun d a => (((2 : ℝ) ^ d) ^ 3 * 2 ^ a / X) ^ (1 / 4 : ℝ))]
  have hi (d : ℕ) (_ : d ∈ K.image degree) :
      (∑ a ∈ fibre K degree d, (((2 : ℝ) ^ d) ^ 3 * 2 ^ a / X) ^ (1 / 4 : ℝ)) ≤
        6.30 * (c * v ^ d) := by
    simp_rw [atom]
    apply sum_growing _ hq (by positivity) (by dsimp [c, v]; positivity) cq
    intro a ha
    rw [← atom]
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    obtain ⟨hk, rfl⟩ := mem_filter.mp hk
    have h := hm k (mem_filter.mp hk).1
    change (2 : ℝ) ^ k.1 ≤ sqrt ((2 : ℝ) ^ degree k) at h
    refine (rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) xp.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
    dsimp only [c, v]
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add (by positivity), div_rpow (by positivity) xp.le,
      ← rpow_mul (by positivity), show (3 : ℕ) + (1 / 2 : ℝ) = 7 / 2 by norm_num,
      show (7 / 2 : ℝ) * (1 / 4) = 7 / 8 by norm_num,
      dyadic_rpow, rpow_neg xp.le, div_eq_mul_inv, mul_comm]
  have ho : (∑ d ∈ K.image degree, c * v ^ d) ≤ 2.20 * X ^ (reciprocalExponent / 2) := by
    apply sum_growing _ hv hc (by positivity) cv
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
    dsimp only [v, c]
    rw [← dyadic_rpow]
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by unfold area; positivity) (ht k hk) (by norm_num))
      (by positivity : 0 ≤ X ^ (-(1 / 4) : ℝ))).trans_eq ?_
    rw [← rpow_mul xp.le, ← rpow_add xp]
    congr 1
    norm_num
  calc
    _ ≤ ∑ d ∈ K.image degree, 6.30 * (c * v ^ d) := sum_le_sum hi
    _ = 6.30 * ∑ d ∈ K.image degree, c * v ^ d := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left ho (by norm_num)).trans
      (by nlinarith only [rpow_nonneg xp.le (reciprocalExponent / 2)])

/-- Summing the square root of the reciprocal scale costs fewer than 29
times its largest power. Split each area fibre by its shorter axis. -/
theorem reciprocal_root_sum {X : ℝ} (xp : 0 < X) {K : Finset Cell} (g : Footprint X K) :
    (∑ k ∈ K, sqrt (reciprocalScale X k)) ≤ 29 * X ^ (reciprocalExponent / 2) := by
  let A := K.filter (fun k => k.1 ≤ k.2)
  let B := K.filter (fun k => ¬k.1 ≤ k.2)
  have hA : ∀ k ∈ A, row k ≤ col k := by
    intro k hk
    exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp hk).2
  have hB : ∀ k ∈ B, col k ≤ row k := by
    intro k hk
    exact pow_le_pow_right₀ (by norm_num) (le_of_lt (lt_of_not_ge (mem_filter.mp hk).2))
  have sqSq {z : ℝ} (hz : 0 ≤ z) :
      sqrt (sqrt z) = z ^ (1 / 4 : ℝ) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hz]
    norm_num
  have hfirst : (∑ k ∈ A, sqrt (reciprocalScale X k)) ≤ 14.5 * X ^ (reciprocalExponent / 2) := by
    apply le_trans _ (one_axis_reciprocal_sum xp A (fun k hk => g.total k (mem_filter.mp hk).1)
      (fun k hk => (min_eq_left (hA k hk)) ▸ min_axis_le_sqrt_area k))
    exact (sum_congr rfl fun k hk => by unfold reciprocalScale; rw [min_eq_left (hA k hk), sqSq (by
      unfold row area; positivity)]).le
  let sw : Cell ↪ Cell := ⟨Prod.swap, Prod.swap_injective⟩
  have area_swap (k : Cell) : area (sw k) = area k := by
    unfold area degree
    change (2 : ℝ) ^ (k.2 + k.1) = 2 ^ (k.1 + k.2)
    rw [Nat.add_comm]
  have hsecond : (∑ k ∈ B, sqrt (reciprocalScale X k)) ≤ 14.5 * X ^ (reciprocalExponent / 2) := by
    apply le_trans _ (one_axis_reciprocal_sum xp (B.map sw) _ _)
    · rw [sum_map]
      apply le_of_eq (sum_congr rfl fun k hk => ?_)
      unfold reciprocalScale
      rw [min_eq_right (hB k hk), sqSq (by unfold col area; positivity), area_swap]
      rfl
    · intro k hk
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hk
      rw [area_swap]
      exact g.total v (mem_filter.mp hv).1
    · intro k hk
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hk
      rw [area_swap]
      change col v ≤ _
      have hh := min_axis_le_sqrt_area v
      rwa [min_eq_right (hB v hv)] at hh
  have hsplit := sum_filter_add_sum_filter_not K (fun k : Cell => k.1 ≤ k.2)
    (fun k : Cell => sqrt (reciprocalScale X k))
  change (∑ k ∈ A, _) + (∑ k ∈ B, _) = _ at hsplit
  rw [← hsplit]
  linarith only [hfirst, hsecond]

end

end OppermannP2.ScoreSieveDyadicBudget
