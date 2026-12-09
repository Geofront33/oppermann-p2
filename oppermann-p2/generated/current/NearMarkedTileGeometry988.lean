import NearMarkedTilePhysical
import NearScalarQuote988
import NearEnergyShell1000

/-! Place actual long columns in one common shell and quotient mesh. -/
namespace OppermannP2.NearMarkedTileGeometry988

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open NearEnergyShell1000 (longLoss shell_long_floor)
open NearMarkedTilePhysical
open NearScalarQuote988
open ScoreSievePhysicalPackets (mark)

noncomputable section

abbrev boundary : ℝ := 0.442

theorem anchor_floor {n : ℕ} (height : 988 ≤ height2 n) :
    (anchorLog : ℝ) ≤ logReference n := by
  have h := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at h
  norm_num [anchorLog]
  linarith only [h,Real.log_two_gt_d9]

theorem log_one {n : ℕ} (height : 988 ≤ height2 n) : 1 ≤ logReference n := by
  have h := anchor_floor height
  norm_num [anchorLog] at h
  linarith only [h]

theorem axis_cast (s : ℕ) : (axisFloor s:ℝ) = boundary-(shellEnds[s+1]!:ℝ)/988 := by
  unfold axisFloor boundary
  push_cast
  norm_num

theorem shell_floor {n : ℕ} {k : Cell} {s : ℕ} (height : 988 ≤ height2 n)
    (shell : longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]!) :
    (axisFloor s:ℝ)*height2 n ≤ (k.1:ℝ) := by
  rw [axis_cast]
  exact shell_long_floor (by norm_num : (0:ℝ)<988) height (mem_Ico.mp shell).2

theorem smooth_cast (i : ℕ) : (smoothCap i:ℝ) =
    max 0.044 (min (31/250) (1.000456*((areaEnd i:ℝ)+2/988)-boundary)) := by
  unfold smoothCap boundary
  push_cast
  norm_num

/-- The actual smoothness cap at every height on the same ray. -/
theorem smooth_le {n : ℕ} {k : Cell} {i : ℕ} (height : 988 ≤ height2 n)
    (area : (k.1:ℝ)+k.2 ≤ (areaEnd i:ℝ)*height2 n) :
    min ((31/250:ℝ)*logReference n)
      (1.000456*((k.1:ℝ)+k.2+2)*log 2-boundary*logReference n) ≤
        (smoothCap i:ℝ)*logReference n := by
  let L := logReference n
  have L0 : 0 ≤ L := zero_le_one.trans (log_one height)
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have A := mul_le_mul_of_nonneg_right area l2
  rw [mul_assoc,height2_log] at A
  have H := mul_le_mul_of_nonneg_right height l2
  rw [height2_log] at H
  have cap : 1.000456*((k.1:ℝ)+k.2+2)*log 2-boundary*L ≤
      (1.000456*((areaEnd i:ℝ)+2/988)-boundary)*L := by
    linarith only [A,H]
  rw [smooth_cast]
  refine (min_le_min le_rfl cap).trans ?_
  rw [←min_mul_of_nonneg _ _ L0]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) L0

theorem edge_cast (s j : ℕ) : (quotientEnd s j : ℝ) =
    (quotientLeft s : ℝ)+(j : ℝ)*(quotientStep s : ℝ) := by
  unfold quotientEnd
  push_cast
  rfl

theorem edge_fin {s : ℕ} (hs : s < 6) :
    (0 : ℝ) < quotientLeft s ∧ (0 : ℝ) < quotientStep s := by
  have a : (0 : ℚ) < quotientLeft s := by interval_cases s <;> decide +kernel
  have b : (0 : ℚ) < quotientStep s := by interval_cases s <;> decide +kernel
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

theorem edge_width (s j : ℕ) : (quotientEnd s (j+1) : ℝ)-(quotientEnd s j : ℝ) =
    (quotientStep s : ℝ) := by
  rw [edge_cast,edge_cast,Nat.cast_succ]
  ring

theorem quotient_span {n m s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 988 ≤ height2 n)
    (shell : longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]!)
    (top : (k.1 : ℝ) ≤ boundary*height2 n) (large : 3 ≤ cutoff n)
    (actual : m ∈ columns n boundary terminal k) :
    (quotientEnd s 0 : ℝ) ≤ quotientPosition n m ∧
      quotientPosition n m ≤ (quotientEnd s 12 : ℝ) := by
  let L := logReference n
  have Lpos : 0 < L := by
    have b := anchor_floor height
    change 0 < logReference n
    norm_num [anchorLog] at b
    linarith only [b]
  have l2 := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have low := mul_le_mul_of_nonneg_right (shell_floor height shell) l2
  have high := mul_le_mul_of_nonneg_right top l2
  have anchor := mul_le_mul_of_nonneg_right height l2
  rw [mul_assoc,height2_log] at low high
  rw [height2_log] at anchor
  obtain ⟨tlo,thi,mlo,mhi⟩ := logarithms large actual
  unfold quotientPosition
  have left : quotientEnd s 0 = quotientLeft s := by simp [quotientEnd]
  have right : quotientEnd s 12 = quotientRight := by unfold quotientEnd quotientStep; ring
  rw [left,right]
  constructor
  · apply (le_div_iff₀ Lpos).mpr
    unfold quotientLeft
    push_cast
    nlinarith only [thi,mlo,low]
  · apply (div_le_iff₀ Lpos).mpr
    norm_num [quotientRight,boundary] at high ⊢
    nlinarith only [tlo,mhi,high,anchor]

theorem tag_floor {n m s j : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 988 ≤ height2 n)
    (shell : longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]!)
    (large : 3 ≤ cutoff n) (actual : m ∈ columns n boundary terminal k)
    (qhigh : quotientPosition n m ≤ (quotientEnd s (j+1) : ℝ)) :
    77 ≤ (markFloor s j : ℝ)*logReference n ∧
      (markFloor s j : ℝ)*logReference n ≤ log (mark n m : ℝ) := by
  let L := logReference n
  have Llo := anchor_floor height
  norm_num [anchorLog] at Llo
  have Lpos : 0 < L := by change 0 < logReference n; linarith only [Llo]
  have cb : (markFloor s j : ℝ)*L =
      max (0.124*L) (((axisFloor s : ℝ)-(quotientEnd s (j+1) : ℝ))*L) := by
    unfold markFloor
    push_cast
    rw [max_mul_of_nonneg _ _ Lpos.le]
  have low := mul_le_mul_of_nonneg_right (shell_floor height shell)
    (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [mul_assoc,height2_log] at low
  obtain ⟨tlo,_,mlo,_⟩ := logarithms large actual
  have q := (div_le_iff₀ Lpos).mp qhigh
  rw [show logReference n = L from rfl,cb]
  exact ⟨(show (77 : ℝ) ≤ 0.124*L by linarith only [Llo]).trans (le_max_left _ _),
    max_le tlo (by nlinarith only [q,low,mlo])⟩

theorem width_floor {n s : ℕ} (height : 988 ≤ height2 n) (hs : s < 6) :
    15.75 ≤ (quotientStep s:ℝ)*logReference n := by
  have coef : 0 ≤ (quotientStep s:ℝ) := (edge_fin hs).2.le
  apply le_trans ?_ (mul_le_mul_of_nonneg_left (anchor_floor height) coef)
  have bound : (15.75:ℚ) ≤ quotientStep s*anchorLog := by
    interval_cases s <;> decide +kernel
  have cast : ((15.75:ℚ):ℝ) ≤ (quotientStep s:ℝ)*(anchorLog:ℝ) := by exact_mod_cast bound
  norm_num at cast ⊢
  exact cast

#print axioms smooth_le
#print axioms quotient_span
#print axioms tag_floor
#print axioms width_floor

end
end OppermannP2.NearMarkedTileGeometry988
