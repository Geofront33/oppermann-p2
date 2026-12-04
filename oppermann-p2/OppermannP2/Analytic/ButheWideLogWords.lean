import OppermannP2.Analytic.ExplicitChebyshevButheChunk
import Mathlib.Algebra.Order.Floor.Div

/-! Sharp fixed-point logarithms from the checked fractional binary grid. -/

namespace OppermannP2.ButheTransfer

open Real OppermannP2.ExplicitChebyshevButhe
open private q lnLo lnHi lo_ln hi_ln log_dyadic_lower log_dyadic_upper from
  OppermannP2.Analytic.ExplicitChebyshevSmall
open private gridOfReplay gridChecked from OppermannP2.Analytic.ExplicitChebyshevButheGrid

private abbrev mantissaNumerator (b : ℕ) : ℕ := b * 2 ^ 24
private abbrev mantissaDenominator (b : ℕ) : ℕ := 2 ^ b.log2
private abbrev gridIndex (b j : ℕ) : ℕ := b.log2 * gridPrecision + j
private abbrev gridLower (b j : ℕ) : ℕ := gridAt j * mantissaDenominator b
private abbrev gridPred (b j : ℕ) : ℕ := (gridAt j - 1) * mantissaDenominator b

/-- Compute the lower endpoint at the existing ψ carry scale `4096 * 10^10`. -/
def wideLogLo (b j : ℕ) : ℕ :=
  lnLo * gridIndex b j + logDen * (mantissaNumerator b - gridLower b j) / mantissaNumerator b

/-- Compute the upper endpoint at the existing ψ carry scale `4096 * 10^10`. -/
def wideLogHi (b j : ℕ) : ℕ :=
  lnHi * gridIndex b j + logDen * (mantissaNumerator b - gridPred b j) ⌈/⌉ gridPred b j

/-- Validate a fractional grid bin and the width of its resulting integer interval.
The bound `4600000 / logDen` is less than `1.124 · 10⁻⁷`. -/
abbrev WideLogCheck (b j : ℕ) : Prop :=
  b.log2 ≤ 36 ∧ j < gridPrecision ∧ 1 < gridAt j ∧ gridLower b j ≤ mantissaNumerator b ∧
    wideLogHi b j ≤ wideLogLo b j + 4600000

private def searchGridBin (u offset : ℕ) : ℕ → ℕ
  | 0 => offset
  | depth + 1 =>
    let mid := offset + 2 ^ depth
    if gridAt mid ≤ u then searchGridBin u mid depth else searchGridBin u offset depth

private theorem searchGridBin_crossing {u offset depth : ℕ} (lo : gridAt offset ≤ u)
    (hi : u < gridAt (offset + 2 ^ depth)) :
    let j := searchGridBin u offset depth
    offset ≤ j ∧ j < offset + 2 ^ depth ∧ gridAt j ≤ u ∧ u < gridAt (j + 1) := by
  induction depth generalizing offset with
  | zero => exact ⟨le_rfl, Nat.lt_succ_self _, lo, hi⟩
  | succ depth ih =>
    let mid := offset + 2 ^ depth
    have middle : mid + 2 ^ depth = offset + 2 ^ (depth + 1) := by
      rw [pow_succ, Nat.mul_two]
      exact Nat.add_assoc _ _ _
    dsimp only [searchGridBin]
    split
    · rename_i left
      obtain ⟨ll, hh, clo, chi⟩ := ih left (by rwa [middle])
      exact ⟨(Nat.le_add_right _ _).trans ll, middle ▸ hh, clo, chi⟩
    · rename_i left
      obtain ⟨ll, hh, clo, chi⟩ := ih lo (lt_of_not_ge left)
      have wide : offset + 2 ^ depth ≤ offset + 2 ^ (depth + 1) :=
        Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ depth)) _
      exact ⟨ll, hh.trans_le wide, clo, chi⟩

/-- Find the grid bin of the rational mantissa by twelve integer comparisons. -/
def proposeWideLogBin (b : ℕ) : ℕ :=
  searchGridBin (mantissaNumerator b / mantissaDenominator b) 0 12

private theorem center_bounds {j : ℕ} (hj : j < gridPrecision) (ha : 1 < gridAt j) :
    log ((gridAt j - 1 : ℕ) : ℝ) ≤ ((24 * gridPrecision + j : ℕ) : ℝ) * log 2 / gridPrecision ∧
      ((24 * gridPrecision + j : ℕ) : ℝ) * log 2 / gridPrecision ≤ log (gridAt j) := by
  have a := gridOfReplay hj.le gridChecked
  have lo := log_dyadic_lower (zero_lt_one.trans ha) a.2
  have hi := log_dyadic_upper (Nat.sub_pos_of_lt ha) a.1.le
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hi),
    (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using lo)⟩

private theorem log_exactRatios {b j : ℕ} (bp : 0 < b) (hj : j < gridPrecision)
    (ha : 1 < gridAt j) (aligned : gridLower b j ≤ mantissaNumerator b) :
    (gridIndex b j : ℝ) * log 2 / gridPrecision +
        ((mantissaNumerator b - gridLower b j : ℕ) : ℝ) / mantissaNumerator b ≤ log b ∧
    log b ≤ (gridIndex b j : ℝ) * log 2 / gridPrecision +
        ((mantissaNumerator b - gridPred b j : ℕ) : ℝ) / gridPred b j := by
  let v := mantissaNumerator b
  let R := mantissaDenominator b
  let u : ℝ := (v : ℝ) / R
  let a := gridAt j
  have bp' : 0 < (b : ℝ) := by exact_mod_cast bp
  have pR : 0 < (R : ℝ) := by exact_mod_cast (by positivity : 0 < R)
  have pv : 0 < (v : ℝ) := by exact_mod_cast (by unfold v; positivity : 0 < v)
  have pu : 0 < u := div_pos pv pR
  have pa : 0 < (a : ℝ) := by exact_mod_cast zero_lt_one.trans ha
  have padjN : 0 < a - 1 := Nat.sub_pos_of_lt ha
  have padj : 0 < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast padjN
  have aligned' : gridPred b j ≤ v :=
    (Nat.mul_le_mul_right R (Nat.sub_le a 1)).trans aligned
  have logu : log u = log b + (24 - (b.log2 : ℝ)) * log 2 := by
    rw [show log u = log (v : ℝ) - log (R : ℝ) from log_div pv.ne' pR.ne']
    simp only [v, R, mantissaNumerator, mantissaDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      log_mul bp'.ne' (by positivity : (2 : ℝ) ^ (24 : ℕ) ≠ 0), log_pow]
    ring
  have cDiff : ((24 * gridPrecision + j : ℕ) : ℝ) * log 2 / gridPrecision =
      (gridIndex b j : ℝ) * log 2 / gridPrecision + (24 - (b.log2 : ℝ)) * log 2 := by
    unfold gridIndex
    push_cast
    norm_num [gridPrecision]
    ring
  have ratiosLow : ((v - gridLower b j : ℕ) : ℝ) / v = (u - a) / u := by
    rw [Nat.cast_sub aligned]
    change ((v : ℝ) - ((a * R : ℕ) : ℝ)) / v = _
    push_cast
    dsimp only [u]
    field_simp
  have ratiosHigh : ((v - gridPred b j : ℕ) : ℝ) / gridPred b j =
      (u - ((a - 1 : ℕ) : ℝ)) / ((a - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub aligned']
    change ((v : ℝ) - (((a - 1) * R : ℕ) : ℝ)) / (((a - 1) * R : ℕ) : ℝ) = _
    simp only [Nat.cast_mul]
    dsimp only [u]
    field_simp
  have comparisonLo : (u - a) / u ≤ log u - log a := by
    have h := one_sub_inv_le_log_of_pos (div_pos pu pa)
    rw [log_div pu.ne' pa.ne', inv_div] at h
    rwa [sub_div, div_self pu.ne']
  have comparisonHi : log u - log ((a - 1 : ℕ) : ℝ) ≤
      (u - ((a - 1 : ℕ) : ℝ)) / ((a - 1 : ℕ) : ℝ) := by
    have h := log_le_sub_one_of_pos (div_pos pu padj)
    rw [log_div pu.ne' padj.ne'] at h
    rwa [sub_div, div_self padj.ne']
  have anchor := center_bounds hj ha
  rw [cDiff] at anchor
  change (gridIndex b j : ℝ) * log 2 / gridPrecision + ((v - gridLower b j : ℕ) : ℝ) / v ≤ log b ∧
    log b ≤ (gridIndex b j : ℝ) * log 2 / gridPrecision +
      ((v - gridPred b j : ℕ) : ℝ) / gridPred b j
  rw [ratiosLow, ratiosHigh]
  exact ⟨by linarith only [anchor.2, comparisonLo, logu],
    by linarith only [anchor.1, comparisonHi, logu]⟩

private theorem cast_div_floor {n k D : ℕ} (d : 0 < (D : ℝ)) :
    (((D * n / k : ℕ) : ℝ) / D) ≤ (n : ℝ) / k := by
  apply (div_le_iff₀ d).mpr
  calc
    _ ≤ ((D * n : ℕ) : ℝ) / k := Nat.cast_div_le
    _ = _ := by push_cast; ring

private theorem cast_div_ceil {n k D : ℕ} (kpos : 0 < k) (d : 0 < (D : ℝ)) :
    (n : ℝ) / k ≤ (((D * n ⌈/⌉ k : ℕ) : ℝ) / D) := by
  have kn : 0 < (k : ℝ) := by exact_mod_cast kpos
  have h : (D * n : ℝ) ≤ (k : ℝ) * ((D * n ⌈/⌉ k : ℕ) : ℝ) := by
    exact_mod_cast le_smul_ceilDiv (b := D * n) kpos
  exact (div_le_div_iff₀ kn d).mpr (by simpa only [mul_comm] using h)

/-- The checked integer endpoints enclose the logarithm and have certified width. -/
theorem wideLog_sound {b j : ℕ} (bp : 0 < b) (check : WideLogCheck b j) :
    (wideLogLo b j : ℝ) / logDen ≤ log b ∧ log b ≤ (wideLogHi b j : ℝ) / logDen ∧
    (wideLogHi b j : ℝ) / logDen - (wideLogLo b j : ℝ) / logDen ≤ (4600000 : ℝ) / logDen := by
  obtain ⟨_, hj, ha, aligned, narrow⟩ := check
  have D : 0 < (logDen : ℝ) := by norm_num [logDen, gridPrecision, q]
  have gp : 0 < gridPred b j := Nat.mul_pos (Nat.sub_pos_of_lt ha) (by positivity)
  have kl : ((lnLo * gridIndex b j : ℕ) : ℝ) / logDen ≤
      (gridIndex b j : ℝ) * log 2 / gridPrecision := by
    have t := mul_le_mul_of_nonneg_left lo_ln (Nat.cast_nonneg (α := ℝ) (gridIndex b j))
    norm_num [logDen, gridPrecision, q] at t ⊢
    linarith only [t]
  have ku : (gridIndex b j : ℝ) * log 2 / gridPrecision ≤
      ((lnHi * gridIndex b j : ℕ) : ℝ) / logDen := by
    have t := mul_le_mul_of_nonneg_left hi_ln (Nat.cast_nonneg (α := ℝ) (gridIndex b j))
    norm_num [logDen, gridPrecision, q] at t ⊢
    linarith only [t]
  have logs := log_exactRatios bp hj ha aligned
  refine ⟨?_, ?_, ?_⟩
  · rw [wideLogLo, Nat.cast_add, add_div]
    exact (add_le_add kl (cast_div_floor D)).trans logs.1
  · rw [wideLogHi, Nat.cast_add, add_div]
    exact logs.2.trans (add_le_add ku (cast_div_ceil gp D))
  · have h : (wideLogHi b j : ℝ) ≤ (wideLogLo b j : ℝ) + 4600000 := by exact_mod_cast narrow
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h]) D.le

private theorem floor_word_loss {D n k : ℕ} (hk : 0 < k) :
    (D : ℝ) * ((n : ℝ) / k) ≤ ((D * n / k : ℕ) : ℝ) + 1 := by
  have fit : D * n < (D * n / k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast fit.le)

private theorem ceil_word_loss {D n k : ℕ} (hk : 0 < k) :
    ((D * n ⌈/⌉ k : ℕ) : ℝ) ≤ (D : ℝ) * ((n : ℝ) / k) + 1 := by
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Nat.ceilDiv_eq_add_pred_div]
  calc
    _ ≤ ((D * n + k - 1 : ℕ) : ℝ) / k := Nat.cast_div_le
    _ ≤ ((D * n + k : ℕ) : ℝ) / k :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (D * n + k) 1) kp.le
    _ = _ := by push_cast; rw [add_div, div_self kp.ne', mul_div_assoc]

private theorem rational_correction_width {v A B R : ℕ} (hr : 0 < R) (hs : B + R = A)
    (hbase : 16777215 * R ≤ B) (hA : A ≤ v) (hrel : 5800 * (v - A) ≤ A) :
    ((v - B : ℕ) : ℝ) / B - ((v - A : ℕ) : ℝ) / v ≤ 0.00000009 := by
  have bp : 0 < B := (Nat.mul_pos (by decide) hr).trans_le hbase
  have bv : B ≤ v := (by omega : B ≤ A).trans hA
  have vp : 0 < v := bp.trans_le bv
  have b : 0 < (B : ℝ) := by exact_mod_cast bp
  have w : 0 < (v : ℝ) := by exact_mod_cast vp
  have sum : (B : ℝ) + R = A := by exact_mod_cast hs
  have base : (16777215 : ℝ) * R ≤ B := by exact_mod_cast hbase
  have rel : (5800 : ℝ) * ((v : ℝ) - A) ≤ A := by
    have cast : (5800 : ℝ) * ((v - A : ℕ) : ℝ) ≤ A := by exact_mod_cast hrel
    simpa only [Nat.cast_sub hA] using cast
  have align : (A : ℝ) ≤ v := by exact_mod_cast hA
  have lo : ((v : ℝ) - A) / v ≤ 1 / 5800 := by
    apply (div_le_iff₀ w).mpr
    linarith only [rel, align]
  have hi : ((v : ℝ) - B) / B ≤ 0.000173 := by
    apply (div_le_iff₀ b).mpr
    linarith only [rel, sum, base]
  have hR : (R : ℝ) / B ≤ 1 / 16777215 := by
    apply (div_le_iff₀ b).mpr
    linarith only [base]
  have upper_nonneg : 0 ≤ ((v : ℝ) - B) / B := by
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast bv)) b.le
  have prod := mul_le_mul lo hi upper_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5800)
  have decomp : ((v : ℝ) - B) / B - ((v : ℝ) - A) / v =
      (R : ℝ) / B + (((v : ℝ) - A) / v) * (((v : ℝ) - B) / B) := by
    rw [← sum]
    field_simp
    ring
  rw [Nat.cast_sub bv, Nat.cast_sub hA]
  linarith only [decomp, hR, prod]

/-- The width check succeeds if the normalized value is at most `1/5800`
above the grid anchor. The argument keeps both fixed-point rounding losses. -/
theorem wideLogCheck_of_relative {b j : ℕ} (he : b.log2 ≤ 36) (hj : j < gridPrecision)
    (ha : 2^24 ≤ gridAt j) (aligned : gridLower b j ≤ mantissaNumerator b)
    (near : 5800 * (mantissaNumerator b - gridLower b j) ≤ gridLower b j) :
    WideLogCheck b j := by
  have apos : 1 < gridAt j := (by decide : 1 < 2^24).trans_le ha
  refine ⟨he, hj, apos, aligned, ?_⟩
  let v := mantissaNumerator b
  let A := gridLower b j
  let B := gridPred b j
  let R := mantissaDenominator b
  have sum : B + R = A := by
    change (gridAt j - 1) * R + R = gridAt j * R
    nth_rw 2 [← one_mul R]
    rw [← Nat.add_mul, Nat.sub_add_cancel apos.le]
  have base : 16777215 * R ≤ B :=
    Nat.mul_le_mul_right _ (by omega)
  have rpos : 0 < R := by positivity
  have bp : 0 < B := (Nat.mul_pos (by decide) rpos).trans_le base
  have vp : 0 < v := bp.trans_le ((by omega : B ≤ A).trans aligned)
  let L := logDen * (v - A) / v
  let H := logDen * (v - B) ⌈/⌉ B
  let lowRat := ((v - A : ℕ) : ℝ) / v
  let highRat := ((v - B : ℕ) : ℝ) / B
  let k := gridIndex b j
  have gap : highRat - lowRat ≤ 0.00000009 :=
    rational_correction_width (v := v) (A := A) (B := B) (R := R) rpos sum base aligned near
  have scaled : (40960000000000 : ℝ) * (highRat - lowRat) ≤ 3686400 := by
    calc
      _ ≤ (40960000000000 : ℝ) * 0.00000009 := by linarith only [gap]
      _ = _ := by norm_num
  have scale : (logDen : ℝ) = 40960000000000 := by norm_num [logDen, gridPrecision, q]
  have lossLo : (40960000000000 : ℝ) * lowRat ≤ (L : ℝ) + 1 := by
    rw [← scale]
    exact floor_word_loss (D := logDen) (n := v - A) vp
  have lossHi : (H : ℝ) ≤ (40960000000000 : ℝ) * highRat + 1 := by
    rw [← scale]
    exact ceil_word_loss (D := logDen) (n := v - B) bp
  have index : (k : ℝ) ≤ 151552 := by
    have bound : k ≤ 151552 := by
      dsimp only [k, gridIndex]
      norm_num [gridPrecision] at hj ⊢
      omega
    exact_mod_cast bound
  have lower : (wideLogLo b j : ℝ) = (6931471803 : ℝ) * k + L := by
    exact_mod_cast (show wideLogLo b j = 6931471803 * k + L from rfl)
  have upper : (wideLogHi b j : ℝ) = (6931471808 : ℝ) * k + H := by
    exact_mod_cast (show wideLogHi b j = 6931471808 * k + H from rfl)
  have h : (wideLogHi b j : ℝ) ≤ (wideLogLo b j : ℝ) + 4600000 := by
    rw [lower, upper]
    linarith only [lossLo, lossHi, scaled, index]
  exact_mod_cast h

private theorem grid_minimum {j : ℕ} (hj : j ≤ gridPrecision) : 2^24 ≤ gridAt j := by
  apply (Nat.pow_le_pow_iff_left (by decide : gridPrecision ≠ 0)).mp
  rw [← Nat.pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)).trans
    (gridOfReplay hj gridChecked).2

private theorem next_grid_ratio {j : ℕ} (hj : j < gridPrecision) :
    (gridAt (j + 1) : ℝ) ≤ (gridAt j : ℝ) * (1 + 1 / 5800) := by
  have pow_ratio : (2 : ℝ) < (1 + 1 / 5900) ^ gridPrecision := by
    apply (log_lt_log_iff (by norm_num) (pow_pos (by norm_num) _)).mp
    rw [log_pow]
    have lower := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 5900)
    have upper := log_two_lt_d9
    norm_num [gridPrecision] at lower upper ⊢
    linarith only [lower, upper]
  have earlier := (gridOfReplay hj.le gridChecked).2
  have later := (gridOfReplay (Nat.succ_le_of_lt hj) gridChecked).1.le
  change (gridAt (j + 1) - 1) ^ gridPrecision ≤ 2 ^ (24 * gridPrecision + j + 1) at later
  rw [pow_succ (2 : ℕ) (24 * gridPrecision + j)] at later
  have signed : (((gridAt (j + 1) - 1 : ℕ) : ℝ) ^ gridPrecision) ≤
      (gridAt j : ℝ) ^ gridPrecision * 2 := by
    exact_mod_cast later.trans (Nat.mul_le_mul_right 2 earlier)
  have upper : ((gridAt (j + 1) - 1 : ℕ) : ℝ) ≤ (gridAt j : ℝ) * (1 + 1 / 5900) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity :
      0 ≤ (gridAt j : ℝ) * (1 + 1 / 5900)) (by decide : gridPrecision ≠ 0)).mp
    rw [mul_pow]
    exact signed.trans (mul_le_mul_of_nonneg_left pow_ratio.le (by positivity))
  have prev : (16777216 : ℝ) ≤ gridAt j := by exact_mod_cast grid_minimum hj.le
  have cur : 1 ≤ gridAt (j + 1) := (by decide : 1 ≤ 2^24).trans (grid_minimum (Nat.succ_le_of_lt hj))
  rw [Nat.cast_sub cur, Nat.cast_one] at upper
  linarith only [upper, prev]

/-- The executable bin search succeeds at every positive input whose binary
exponent is at most 36. Adjacent spacing follows from the checked grid. -/
theorem wideLogCheck_proposed {b : ℕ} (bp : 0 < b) (he : b.log2 ≤ 36) :
    WideLogCheck b (proposeWideLogBin b) := by
  let R := mantissaDenominator b
  let v := mantissaNumerator b
  let u := v / R
  have Rpos : 0 < R := by positivity
  have left₀ : 2^24 * R ≤ v := by
    unfold v mantissaNumerator
    rw [Nat.mul_comm (2^24)]
    exact Nat.mul_le_mul_right _ ((Nat.le_log2 bp.ne').mp le_rfl)
  have right₀ : v < 2^25 * R := by
    unfold v mantissaNumerator R mantissaDenominator
    have small := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := b)) (by decide : 0 < 2^24)
    calc
      _ < 2 ^ (b.log2 + 1) * 2 ^ 24 := small
      _ = 2 ^ 25 * 2 ^ b.log2 := by rw [Nat.pow_succ 2 b.log2]; ring
  have left : gridAt 0 ≤ u := by
    rw [show gridAt 0 = 2^24 by decide +kernel]
    exact (Nat.le_div_iff_mul_le Rpos).mpr left₀
  have right : u < gridAt gridPrecision := by
    rw [show gridAt gridPrecision = 2^25 by decide +kernel]
    exact (Nat.div_lt_iff_lt_mul Rpos).mpr right₀
  let j := proposeWideLogBin b
  have crossing : 0 ≤ j ∧ j < gridPrecision ∧ gridAt j ≤ u ∧ u < gridAt (j + 1) :=
    searchGridBin_crossing (depth := 12) left right
  obtain ⟨_, hj, gj, gn⟩ := crossing
  have bottom : gridLower b j ≤ v := (Nat.le_div_iff_mul_le Rpos).mp gj
  have top : v < gridAt (j + 1) * R := (Nat.div_lt_iff_lt_mul Rpos).mp gn
  have top' : (v : ℝ) ≤ (gridAt (j + 1) : ℝ) * R := by exact_mod_cast top.le
  have scale := mul_le_mul_of_nonneg_right (next_grid_ratio hj) (Nat.cast_nonneg (α := ℝ) R)
  have label : ((gridLower b j : ℕ) : ℝ) = (gridAt j : ℝ) * R := Nat.cast_mul _ _
  have near : (5800 : ℝ) * ((v : ℝ) - (gridLower b j : ℝ)) ≤ (gridLower b j : ℝ) := by
    rw [label]
    linarith only [top', scale]
  rw [← Nat.cast_sub bottom] at near
  exact wideLogCheck_of_relative he hj (grid_minimum hj.le) bottom (by exact_mod_cast near)

/-- Compute both endpoints using the same binary search. -/
def wideLogWords (b : ℕ) : ℕ × ℕ :=
  let j := proposeWideLogBin b
  (wideLogLo b j, wideLogHi b j)

/-- The executable logarithm word validates itself for every supported input. -/
theorem wideLogWords_sound {b : ℕ} (bp : 0 < b) (he : b.log2 ≤ 36) :
    ((wideLogWords b).1 : ℝ) / logDen ≤ log b ∧ log b ≤ ((wideLogWords b).2 : ℝ) / logDen ∧
    (wideLogWords b).2 ≤ (wideLogWords b).1 + 4600000 := by
  have valid := wideLogCheck_proposed bp he
  have correct := wideLog_sound bp valid
  exact ⟨correct.1, correct.2.1, valid.2.2.2.2⟩

/-- The proposed bin at the right endpoint of the direct Büthe computation. -/
theorem wideLogCheck_early_end : WideLogCheck (5 * 10^10) (proposeWideLogBin (5 * 10^10)) := by
  decide +kernel

/-- A non-power input whose binary logarithm has integer part 36 is accepted. -/
theorem wideLogCheck_exponent36 : WideLogCheck (2^36 + 1) (proposeWideLogBin (2^36 + 1)) := by
  decide +kernel

end OppermannP2.ButheTransfer
