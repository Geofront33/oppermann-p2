import LegendreP2.FullScoreBoxes
import Batteries.Tactic.OpenPrivate

/-! Dyadic moments for the tapered score-sieve rectangle. -/

namespace OppermannP2.ScoreSieveDyadicBudget

open Finset Real LegendreP2.FullScore
open private sum_fibres fibre inj_degree col_eq sq_root_pow from LegendreP2.FullScoreBoxes

noncomputable section

abbrev gross : ℝ := 11 / 20
abbrev alpha : ℝ := 13787 / 100000
abbrev physicalAlpha : ℝ := 689 / 5000
abbrev rowCap : ℝ := 261871 / 1000000
abbrev columnCap : ℝ := 125 / 263
abbrev beta : ℝ := 14 / 29
abbrev diagonalExponent : ℝ := 4811 / 10000
abbrev positiveExponent : ℝ := 216287 / 450000
abbrev reciprocalExponent : ℝ := 37 / 80
abbrev rowExponent : ℝ := 811871 / 2000000

structure Footprint (X : ℝ) (K : Finset Cell) : Prop where
  total : ∀ k ∈ K, area k ≤ X ^ gross
  rowCap : ∀ k ∈ K, row k ≤ X ^ OppermannP2.ScoreSieveDyadicBudget.rowCap
  columnCap : ∀ k ∈ K, col k ≤ X ^ OppermannP2.ScoreSieveDyadicBudget.columnCap
  rowArea : ∀ k ∈ K, area k * row k ≤ X ^ (gross + 4 * alpha / 3)
  columnArea : ∀ k ∈ K, area k * col k ≤ (X ^ beta) ^ 2

def diagonalScale (k : Cell) : ℝ := sqrt (area k * max (row k) (col k))

def positiveScale (X radius : ℝ) (k : Cell) : ℝ :=
  (X * area k ^ 4 * min (row k) (col k) / radius) ^ (1 / 6 : ℝ)

def reciprocalScale (X : ℝ) (k : Cell) : ℝ :=
  sqrt (area k ^ 3 * min (row k) (col k) / X)

def balanceScale (X radius : ℝ) (k : Cell) : ℝ :=
  max (diagonalScale k) (max ((9 / 8) * positiveScale X radius k) (reciprocalScale X k))

private theorem root6_lower : (1.12246 : ℝ) ≤ 2 ^ (1 / 6 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
  rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem root2_lower : (1.41421 : ℝ) ≤ sqrt 2 := by
  exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem root2_upper : sqrt 2 ≤ (1.415 : ℝ) := by
  exact (sqrt_le_left (by norm_num)).mpr (by norm_num)

private theorem dyadic_rpow (d : ℕ) (a : ℝ) :
    ((2 : ℝ) ^ d) ^ a = (2 ^ a) ^ d := by
  rw [← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

private theorem positive_axis_moment {X C : ℝ} (xp : 0 < X) (cp : 0 ≤ C)
    (ds : Finset ℕ) (rows : ℕ → Finset ℕ)
    (htotal : ∀ d ∈ ds, (2 : ℝ) ^ d ≤ X ^ gross)
    (hrow : ∀ d ∈ ds, ∀ a ∈ rows d,
      (2 : ℝ) ^ d * 2 ^ a ≤ X ^ (gross + 4 * alpha / 3)) :
    (∑ d ∈ ds, ∑ a ∈ rows d, C * ((2 : ℝ) ^ (4 * d) * 2 ^ a) ^ (1 / 6 : ℝ)) ≤
      (9.17 * 3.415) * C * X ^ ((4 * gross + 4 * alpha / 3) / 6) := by
  let c : ℝ := C * X ^ ((gross + 4 * alpha / 3) / 6)
  let q : ℝ := 2 ^ (1 / 6 : ℝ)
  let v := sqrt 2
  have hq : 1 < q := by dsimp [q]; linarith only [root6_lower]
  have hv : 1 < v := by dsimp [v]; linarith only [root2_lower]
  have cg : q ≤ 9.17 * (q - 1) := by dsimp [q]; linarith only [root6_lower]
  have vg : v ≤ 3.415 * (v - 1) := by dsimp [v]; linarith only [root2_lower]
  have atom (a d : ℕ) : C * ((2 : ℝ) ^ (4 * d) * 2 ^ a) ^ (1 / 6 : ℝ) =
      (C * ((2 : ℝ) ^ (4 * d)) ^ (1 / 6 : ℝ)) * q ^ a := by
    dsimp only [q]
    rw [mul_rpow (by positivity) (by positivity), mul_assoc, dyadic_rpow a]
  have hi (d : ℕ) (hd : d ∈ ds) :
      (∑ a ∈ rows d, C * ((2 : ℝ) ^ (4 * d) * 2 ^ a) ^ (1 / 6 : ℝ)) ≤
        9.17 * (c * v ^ d) := by
    simp_rw [atom]
    apply sum_growing _ hq (by positivity) (by dsimp [c, v]; positivity) cg
    intro a ha
    rw [← atom]
    have hp : (2 : ℝ) ^ (4 * d) * 2 ^ a ≤
        X ^ (gross + 4 * alpha / 3) * ((2 : ℝ) ^ d) ^ 3 := by
      rw [Nat.mul_comm 4 d, pow_mul, show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one]
      have h := mul_le_mul_of_nonneg_right (hrow d hd a ha) (by positivity : 0 ≤ ((2 : ℝ) ^ d) ^ 3)
      nlinarith only [h]
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hp (by norm_num)) cp).trans_eq ?_
    dsimp only [c, v]
    have he : ((((2 : ℝ) ^ d) ^ 3 : ℝ) ^ (1 / 6 : ℝ)) = (sqrt 2) ^ d := by
      rw [← rpow_natCast_mul (by positivity), show (3 : ℕ) * (1 / 6 : ℝ) = 1 / 2 by norm_num,
        dyadic_rpow, ← sqrt_eq_rpow]
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul xp.le, he, ← mul_assoc]
    congr 2
    ring
  have houter : (∑ d ∈ ds, c * v ^ d) ≤
      3.415 * (C * X ^ ((4 * gross + 4 * alpha / 3) / 6)) := by
    apply sum_growing _ hv (by dsimp [c]; positivity) (by positivity) vg
    intro d hd
    have eq : v ^ d = ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) := by
      dsimp only [v]
      rw [sqrt_eq_rpow, dyadic_rpow]
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (htotal d hd) (by norm_num))
      (by dsimp [c]; positivity)).trans_eq ?_
    dsimp only [c]
    rw [← rpow_mul xp.le, mul_assoc, ← rpow_add xp]
    congr 2
    ring
  calc
    _ ≤ ∑ d ∈ ds, 9.17 * (c * v ^ d) := sum_le_sum hi
    _ = 9.17 * (∑ d ∈ ds, c * v ^ d) := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left houter (by norm_num)).trans_eq (by ring)

private theorem radius_factor {X radius : ℝ} (xp : 0 < X)
    (hrad : 0.4851 * sqrt X ≤ radius) :
    (X / radius) ^ (1 / 6 : ℝ) ≤ 1.13 * X ^ (1 / 12 : ℝ) := by
  have rp : 0 < radius := (mul_pos (by norm_num) (sqrt_pos.mpr xp)).trans_le hrad
  have hc : 0 < sqrt X := sqrt_pos.mpr xp
  have hle : X / radius ≤ (1 / 0.4851) * sqrt X := by
    apply (div_le_iff₀ rp).mpr
    have hn := mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ (1 / 0.4851) * sqrt X)
    nlinarith only [hn, sq_sqrt xp.le]
  refine (rpow_le_rpow (by positivity) hle (by norm_num)).trans ?_
  rw [mul_rpow (by norm_num) hc.le, sqrt_eq_rpow, ← rpow_mul xp.le,
    show (1 / 2 : ℝ) * (1 / 6) = 1 / 12 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg xp.le _)
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
  rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 0.4851)]
  norm_num

private theorem positiveScale_le_row {X radius : ℝ} (xp : 0 < X) (hrad : 0.4851 * sqrt X ≤ radius)
    (k : Cell) :
    positiveScale X radius k ≤ (1.13 * X ^ (1 / 12 : ℝ)) *
      (area k ^ 4 * row k) ^ (1 / 6 : ℝ) := by
  have rp : 0 < radius := (mul_pos (by norm_num) (sqrt_pos.mpr xp)).trans_le hrad
  unfold positiveScale
  rw [show X * area k ^ 4 * min (row k) (col k) / radius =
    (X / radius) * (area k ^ 4 * min (row k) (col k)) by ring,
    mul_rpow (by positivity) (by unfold area row col; positivity)]
  apply mul_le_mul (radius_factor xp hrad) _ (rpow_nonneg (by unfold area row col; positivity) _) (by positivity)
  apply rpow_le_rpow (by unfold area row col; positivity) _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)

theorem positive_point {X radius : ℝ} (xp : 0 < X) (hrad : 0.4851 * sqrt X ≤ radius)
    {K : Finset Cell} (g : Footprint X K) {k : Cell} (hk : k ∈ K) :
    positiveScale X radius k ≤ 1.13 * X ^ positiveExponent := by
  apply (positiveScale_le_row xp hrad k).trans
  have hb : area k ^ 4 * row k ≤ X ^ (4 * gross + 4 * alpha / 3) := by
    rw [show area k ^ 4 * row k = area k ^ 3 * (area k * row k) by ring,
      show 4 * gross + 4 * alpha / 3 = gross * 3 + (gross + 4 * alpha / 3) by ring,
      rpow_add xp, rpow_mul xp.le, rpow_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ (by unfold area; positivity) (g.total k hk) 3)
      (g.rowArea k hk) (by unfold area row; positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by unfold area row; positivity) hb (by norm_num))
    (by positivity : 0 ≤ 1.13 * X ^ (1 / 12 : ℝ))).trans_eq ?_
  rw [← rpow_mul xp.le, mul_assoc, ← rpow_add xp]
  congr 2
  norm_num

/-- The principal positive-frequency scale sums to 35.4 times its
normalized power on any subset of the dyadic footprint. -/
theorem positive_sum {X radius : ℝ} (xp : 0 < X)
    (hrad : 0.4851 * sqrt X ≤ radius) (K : Finset Cell) (g : Footprint X K) :
    (∑ k ∈ K, positiveScale X radius k) ≤ 35.4 * X ^ positiveExponent := by
  have hsum : (∑ k ∈ K,
      (1.13 * X ^ (1 / 12 : ℝ)) * ((area k) ^ 4 * row k) ^ (1 / 6 : ℝ)) ≤
      (9.17 * 3.415) * (1.13 * X ^ (1 / 12 : ℝ)) * X ^ ((4 * gross + 4 * alpha / 3) / 6) := by
    simp only [area, row, ← pow_mul, Nat.mul_comm (degree _) 4]
    rw [sum_fibres K degree inj_degree (fun d a =>
      (1.13 * X ^ (1 / 12 : ℝ)) * ((2 : ℝ) ^ (4 * d) * 2 ^ a) ^ (1 / 6 : ℝ))]
    apply positive_axis_moment xp (by positivity)
    · intro d hd
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
      exact g.total k hk
    · intro d _ a ha
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
      obtain ⟨hk, rfl⟩ := mem_filter.mp hk
      exact g.rowArea k (mem_filter.mp hk).1
  calc
    _ ≤ ∑ k ∈ K, (1.13 * X ^ (1 / 12 : ℝ)) * (area k ^ 4 * row k) ^ (1 / 6 : ℝ) := by
      exact sum_le_sum (fun k _ => positiveScale_le_row xp hrad k)
    _ ≤ _ := hsum.trans (by
      rw [show (9.17 * 3.415) * (1.13 * X ^ (1 / 12 : ℝ)) *
        X ^ ((4 * gross + 4 * alpha / 3) / 6) =
        (9.17 * 3.415 * 1.13) * (X ^ (1 / 12 : ℝ) * X ^ ((4 * gross + 4 * alpha / 3) / 6)) by ring,
        ← rpow_add xp, show (1 / 12 : ℝ) + (4 * gross + 4 * alpha / 3) / 6 = positiveExponent by norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

private theorem axis_bound {X s c : ℝ} (xp : 0 < X) (hl : 1430 ≤ log X)
    (gap : s + 1 / 1430 ≤ 0.6931 * c) {a : ℕ} (bound : (2 : ℝ) ^ a ≤ X ^ s) :
    a ∈ range ⌊c * log X⌋₊ := by
  have h := log_le_log (by positivity) bound
  rw [log_pow, log_rpow xp] at h
  have hlog : (0.6931 : ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  apply mem_range.mpr
  apply Nat.le_floor
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_right gap (show 0 ≤ log X by linarith), hl, h]

theorem grid_size {X : ℝ} (xp : 0 < X) (hl : 1430 ≤ log X) {K : Finset Cell}
    (g : Footprint X K) : (K.card : ℝ) ≤ (0.38 * log X) * (0.70 * log X) ∧
      ((K.image Prod.snd).card : ℝ) ≤ 0.70 * log X := by
  let rows := range ⌊0.38 * log X⌋₊
  let cols := range ⌊0.70 * log X⌋₊
  have hlog : 0 ≤ log X := by linarith only [hl]
  have hi k (hk : k ∈ K) : k ∈ rows ×ˢ cols := mem_product.mpr
    ⟨axis_bound xp hl (by norm_num) (g.rowCap k hk), axis_bound xp hl (by norm_num) (g.columnCap k hk)⟩
  have hr : (rows.card : ℝ) ≤ 0.38 * log X := by
    simpa [rows] using Nat.floor_le (show 0 ≤ 0.38 * log X by positivity)
  have hc : (cols.card : ℝ) ≤ 0.70 * log X := by
    simpa [cols] using Nat.floor_le (show 0 ≤ 0.70 * log X by positivity)
  have hbig := card_le_card hi
  rw [card_product] at hbig
  have hsmall : K.image Prod.snd ⊆ cols := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    exact (mem_product.mp (hi k hk)).2
  exact ⟨(by exact_mod_cast hbig : (K.card : ℝ) ≤ rows.card * cols.card).trans
      (mul_le_mul hr hc (Nat.cast_nonneg _) (by positivity)),
    (by exact_mod_cast card_le_card hsmall : ((K.image Prod.snd).card : ℝ) ≤ cols.card).trans hc⟩

/-- Sum of the column contribution to (B_1) after the row crosses the sieve threshold. -/
theorem crossed_column_sum {X : ℝ} (xp : 0 < X) (K : Finset Cell) (g : Footprint X K)
    (hcross : ∀ k ∈ K, X ^ physicalAlpha / 2 ≤ row k) :
    (∑ k ∈ K, sqrt (area k * col k)) ≤ 9.67 * X ^ diagonalExponent := by
  have hrepr (k : Cell) : sqrt (area k * col k) = area k / (sqrt 2) ^ k.1 := by
    rw [col_eq, area_eq, eq_div_iff (by positivity)]
    calc
      _ = col k * ((sqrt 2) ^ k.1) ^ 2 := by ring
      _ = _ := by rw [sq_root_pow, mul_comm]; rfl
  simp_rw [hrepr]
  unfold area
  rw [sum_fibres K degree inj_degree (fun d a => (2 : ℝ) ^ d / (sqrt 2) ^ a)]
  let C := sqrt 2 / X ^ (physicalAlpha / 2)
  have cp : 0 < C := div_pos (sqrt_pos.mpr (by norm_num)) (rpow_pos_of_pos xp _)
  have inside d (hd : d ∈ K.image degree) :
      (∑ a ∈ fibre K degree d, (2 : ℝ) ^ d / (sqrt 2) ^ a) ≤ 3.415 * (C * 2 ^ d) := by
    apply sum_falling _ (by linarith only [root2_lower]) (by positivity) (by positivity)
      (by linarith only [root2_lower])
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    have hleft := sqrt_le_sqrt (hcross k (mem_filter.mp hk).1)
    rw [sqrt_div (rpow_nonneg xp.le _), sqrt_eq_rpow (X ^ _), ← rpow_mul xp.le,
      show physicalAlpha * (1 / 2) = physicalAlpha / 2 by ring] at hleft
    rw [show sqrt (row k) = (sqrt 2) ^ k.1 by rw [row, sqrt_eq_rpow, dyadic_rpow, ← sqrt_eq_rpow]]
      at hleft
    have h := (div_le_iff₀ (sqrt_pos.mpr (by norm_num))).mp hleft
    dsimp only [C]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (rpow_pos_of_pos xp _)]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) ^ d by positivity)]
  have outside : (∑ d ∈ K.image degree, C * 2 ^ d) ≤ 2 * (C * X ^ gross) := by
    apply sum_growing _ (by norm_num) cp.le (by positivity) (by norm_num)
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
    exact mul_le_mul_of_nonneg_left (g.total k hk) cp.le
  calc
    _ ≤ ∑ d ∈ K.image degree, 3.415 * (C * 2 ^ d) := sum_le_sum inside
    _ = 3.415 * ∑ d ∈ K.image degree, C * 2 ^ d := (mul_sum ..).symm
    _ ≤ 3.415 * (2 * (C * X ^ gross)) := mul_le_mul_of_nonneg_left outside (by norm_num)
    _ = (3.415 * 2 * sqrt 2) * X ^ diagonalExponent := by
      dsimp only [C]
      rw [div_mul_eq_mul_div, mul_div_assoc, ← rpow_sub xp]
      norm_num
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg xp.le _)
      linarith only [root2_upper]

/-- Before crossing the row threshold, fixing the marked column leaves one
increasing dyadic progression of ratio sqrt 2. -/
theorem below_column_sum {X : ℝ} (xp : 0 < X) (hl : 1430 ≤ log X)
    (K : Finset Cell) (g : Footprint X K) :
    (∑ k ∈ K, sqrt (area k * col k)) ≤ 2.4 * log X * X ^ beta := by
  simp_rw [col_eq, col]
  rw [sum_fibres K Prod.snd (fun _ _ s r => Prod.ext r s)
    (fun b a => (2 : ℝ) ^ b * (sqrt 2) ^ a)]
  have hX := rpow_pos_of_pos xp beta
  have hi (b : ℕ) (_ : b ∈ K.image Prod.snd) :
      (∑ a ∈ fibre K Prod.snd b, (2 : ℝ) ^ b * (sqrt 2) ^ a) ≤ 3.415 * X ^ beta := by
    apply sum_growing _ (by linarith only [root2_lower]) (by positivity) hX.le
      (by linarith only [root2_lower])
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    obtain ⟨_, rfl⟩ := mem_filter.mp hk
    change col k * (sqrt 2) ^ k.1 ≤ _
    rw [← col_eq]
    exact (sqrt_le_sqrt (g.columnArea k (mem_filter.mp hk).1)).trans_eq (sqrt_sq hX.le)
  calc
    _ ≤ ∑ b ∈ K.image Prod.snd, 3.415 * X ^ beta := sum_le_sum hi
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right (grid_size xp hl g).2 hX.le
      have hlog : 0 ≤ log X := by linarith
      nlinarith only [h, mul_nonneg hlog hX.le]

end

end OppermannP2.ScoreSieveDyadicBudget
