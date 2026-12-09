import OccupiedSmoothSupport
import SmoothPrimeTail
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.CompactDiagonalGeometry1077

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSievePhysicalPackets (mark)
open ScoreSievePhysical (mem_markedPrimes)
open ShiftedTailTransport (witnessedTailColsAt)
open private long_read_at from ShiftedTailTransport
open private quotient_squarefree mark_dvd from OccupiedNarrowBandEnergy

noncomputable section

/-- Only the anchor for the width of the occupied dyadic box changes. -/
def smoothEnd (areaUpper : ℝ) : ℝ :=
  max 0.044 (min (31/250) (1.000456*(areaUpper+2/1077)-0.4444))

theorem height_floor {n : ℕ} (height : 1077 ≤ height2 n) :
    (1077*0.6931471803 : ℝ) ≤ logReference n := by
  have h := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [height2_log] at h
  linarith only [h, log_two_gt_d9]

theorem smooth_geometry {n : ℕ} {k : Cell} {areaUpper left : ℝ}
    (height : 1077 ≤ height2 n) (area : (k.1 : ℝ)+k.2 ≤ areaUpper*height2 n)
    (left0 : 0 ≤ left) (long : left*height2 n ≤ (k.1 : ℝ)) :
    let L := logReference n
    let t := smoothEnd areaUpper
    let T := exp (t*L)
    (2 : ℝ)^47 ≤ T ∧ 77 ≤ (31/250 : ℝ)*L ∧
      min ((31/250 : ℝ)*L) (1.000456*((k.1 : ℝ)+k.2+2)*log 2-0.4444*L) ≤ log T ∧
      (⌊32*left/t⌋₊ : ℝ)/32*log T ≤ log ((2^k.1 : ℕ) : ℝ) := by
  intro L t T
  have Llo := height_floor height
  have Lp : 0 < L := (by norm_num : (0 : ℝ) < 1077*0.6931471803).trans_le Llo
  have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have exactLog : height2 n*log 2 = L := height2_log n
  have t0 : (0.044 : ℝ) ≤ t := le_max_left _ _
  have tp := (by norm_num : (0 : ℝ) < 0.044).trans_le t0
  have Tlog : log T = t*L := log_exp _
  have anchor := mul_le_mul_of_nonneg_right height l2.le
  rw [exactLog] at anchor
  have large : (2 : ℝ)^47 ≤ T := by
    have h := mul_le_mul_of_nonneg_right t0 Lp.le
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_pow, Tlog]
    norm_num
    linarith only [anchor, h, l2]
  have cut : (77 : ℝ) ≤ (31/250 : ℝ)*L := by change (77 : ℝ) ≤ (31/250 : ℝ)*logReference n; linarith only [Llo]
  have cap : min ((31/250 : ℝ)*L)
      (1.000456*((k.1 : ℝ)+k.2+2)*log 2-0.4444*L) ≤ log T := by
    have scaled := mul_le_mul_of_nonneg_right area l2.le
    rw [mul_assoc, exactLog] at scaled
    have two : 2*log (2 : ℝ) ≤ 2/1077*L := by linarith only [anchor]
    have each : 1.000456*((k.1 : ℝ)+k.2+2)*log 2-0.4444*L ≤
        (1.000456*(areaUpper+2/1077)-0.4444)*L := by linarith only [scaled, two]
    rw [Tlog]
    refine (min_le_min le_rfl each).trans ?_
    rw [← min_mul_of_nonneg _ _ Lp.le]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) Lp.le
  have mesh : (⌊32*left/t⌋₊ : ℝ)/32*log T ≤ log ((2^k.1 : ℕ) : ℝ) := by
    have index := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) left0) tp.le)
    have indexMul := (le_div_iff₀ tp).mp index
    have rate : (⌊32*left/t⌋₊ : ℝ)/32*t ≤ left := by linarith only [indexMul]
    rw [Tlog, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    have m := mul_le_mul_of_nonneg_right long l2.le
    rw [mul_assoc, exactLog] at m
    exact (mul_le_mul_of_nonneg_right rate Lp.le).trans m
  exact ⟨large, cut, cap, mesh⟩

/-- The universal prime-tail error at the new smoothness anchor is
at most .012. No new prime interval table is required. -/
theorem prime_tail_47 {T : ℝ} (large : (2 : ℝ)^47 ≤ T) (P : Finset ℕ)
    (support : ∀ p ∈ P, p.Prime ∧ Odd p ∧ (p : ℝ) ≤ T) :
    SmoothReciprocalEnergy.PrimeTailBound P T 0.012 := by
  have one : (1 : ℝ) < (2 : ℝ)^47 := by norm_num
  have T1 := one.trans_le large
  have logT := log_le_log (zero_lt_one.trans one) large
  rw [log_pow] at logT
  norm_num at logT
  have floor : (32 : ℝ) ≤ log T := by linarith only [logT, log_two_gt_d9]
  have eps : 0.37/log T ≤ (0.012 : ℝ) :=
    (div_le_iff₀ (log_pos T1)).mpr (by linarith only [floor])
  exact fun u hu => (SmoothPrimeTail.prime_tail_bound T1 P support u hu).trans
    (add_le_add le_rfl eps)

/-- An actual marked column supplies the full positive quotient support.
Its logarithmic lower bound retains the physical long index instead
of replacing it by the left endpoint of the entire high family. -/
theorem marked_quotient_log {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (column : m ∈ witnessedTailColsAt n 0.4444 terminal k false)
    (tagged : mark n m ≠ 1) (tag_cap : log (mark n m : ℝ) ≤ 0.4*logReference n) :
    let L := logReference n
    let a := m/mark n m
    let x := (k.1 : ℝ)*log 2
    0 < a ∧ Odd a ∧ Squarefree a ∧
      x-0.4*L ≤ log (a : ℝ) ∧ log (a : ℝ) ≤ x+log 2-(31/250 : ℝ)*L := by
  intro L a x
  have data := long_read_at large (mem_inter.mp column).1
  have divide := mark_dvd n m data.1.2
  have square : Squarefree a := quotient_squarefree n m data.1.2
  have apos : 0 < a := Nat.pos_of_ne_zero square.ne_zero
  have ar : (0 : ℝ) < a := by exact_mod_cast apos
  have mpos : (0 : ℝ) < m := by exact_mod_cast data.1.1
  have product : (mark n m : ℝ)*(a : ℝ) = m := by
    exact_mod_cast Nat.mul_div_cancel' divide
  obtain ⟨prime, tag_lo, _⟩ := mem_markedPrimes.mp ((mem_insert.mp data.2.1).resolve_left tagged)
  have tag_ne : (mark n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr prime.ne_zero
  have logs : log (mark n m : ℝ)+log (a : ℝ) = log (m : ℝ) := by
    rw [← log_mul tag_ne ar.ne', product]
  have odd : Odd a := by
    have whole := data.2.2.2.1
    rw [← Nat.mul_div_cancel' divide] at whole
    exact (Nat.odd_mul.mp whole).2
  obtain ⟨mlow, mhigh⟩ := mem_Ico.mp data.2.2.1
  have left : ((2^k.1 : ℕ) : ℝ) ≤ m := by exact_mod_cast mlow
  have right : (m : ℝ) ≤ 2*((2^k.1 : ℕ) : ℝ) := by exact_mod_cast mhigh.le
  have logM : log ((2^k.1 : ℕ) : ℝ) = x := by push_cast; exact log_pow _ _
  have low := log_le_log (by positivity) left
  have high := log_le_log mpos right
  rw [logM] at low
  rw [log_mul (by norm_num) (by positivity), logM] at high
  have tag_lower : (31/250 : ℝ)*L ≤ log (mark n m : ℝ) := by
    simpa only [log_exp] using log_le_log (exp_pos _) tag_lo
  exact ⟨apos, odd, square, by linarith only [logs, low, tag_cap],
    by linarith only [logs, high, tag_lower]⟩

/-- The high-axis boxes fit a single twelve-interval quotient mesh.
The lower endpoint estimates can still use the sharper column bound
from `marked_quotient_log` when intersecting with this mesh. -/
theorem marked_quotient_high_span {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1077 ≤ height2 n) (long : 0.426*height2 n ≤ (k.1 : ℝ))
    (top : (k.1 : ℝ) ≤ 0.4444*height2 n) (large : 3 ≤ cutoff n)
    (column : m ∈ witnessedTailColsAt n 0.4444 terminal k false)
    (tagged : mark n m ≠ 1) (tag_cap : log (mark n m : ℝ) ≤ 0.4*logReference n) :
    let L := logReference n
    let q := (m/mark n m : ℕ)
    0.026*L ≤ log (q : ℝ) ∧
      log (q : ℝ) ≤ (0.4444+1/1077-31/250)*L := by
  intro L q
  obtain ⟨_, _, _, bot, high⟩ := marked_quotient_log large column tagged tag_cap
  have l2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have anchor := mul_le_mul_of_nonneg_right height l2
  have left := mul_le_mul_of_nonneg_right long l2
  have right := mul_le_mul_of_nonneg_right top l2
  rw [height2_log] at anchor
  rw [mul_assoc, height2_log] at left right
  exact ⟨by linarith only [left, bot], by linarith only [anchor, right, high]⟩

/-- The same geometry bounds every ordinary prime of the actual marked
quotient, using the existing occupied-box comparison. -/
theorem marked_quotient_factor {n m p : ℕ} {terminal : ℕ → ℤ} {k : Cell} {areaUpper : ℝ}
    (height : 1077 ≤ height2 n) (area : (k.1 : ℝ)+k.2 ≤ areaUpper*height2 n)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (column : m ∈ witnessedTailColsAt n 0.4444 terminal k false)
    (factor : p ∈ (m/mark n m).primeFactors) :
    p.Prime ∧ Odd p ∧ (p : ℝ) ≤ exp (smoothEnd areaUpper*logReference n) := by
  have logL : 1 ≤ logReference n := by linarith only [height_floor height]
  obtain ⟨prime, odd, cap⟩ := OccupiedSmoothSupport.witnessed_factor logL (by norm_num)
    large choices column factor
  obtain ⟨_, _, smooth, _⟩ := smooth_geometry height area (left := 0) le_rfl
    (by simpa only [zero_mul] using (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1))
  exact ⟨prime, odd, (log_le_log_iff (Nat.cast_pos.mpr prime.pos) (exp_pos _)).mp (cap.trans smooth)⟩

end

end OppermannP2.CompactDiagonalGeometry1077
