import OppermannP2.Analytic.HighD9NoPsiLower
import OppermannP2.Analytic.HighD9RefundReadout
import OppermannP2.Analytic.SchoenfeldSieveInputs

/-! Realize an additional pair refund above the fixed high cutoff. -/

namespace OppermannP2.HighD9NoPsi

open Finset DyadicBandNoPairs SievePointwise
open HalfTable (Bounds quarterPrefix scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HighMarkedHarmonicNoPsi (exact_total snapshot_checked spatialDebit)
open private window_x from OppermannP2.DyadicBandNoPairs
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9
open private mainTable pairTable rough3590Digit rough3589Digit top3590Tail top3589Tail
  credit3590Tail credit3589Tail from OppermannP2.Analytic.HighD9RefundReadout

set_option Elab.async false
set_option exponentiation.threshold 20000
set_option maxRecDepth 60000
set_option maxHeartbeats 1500000

private theorem verify_lower {h n B T credit count : ℕ}
    (band : h=3589 ∨ h=3590)
    (lo : 2^h ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^(h+1))
    (fits : count ≤ 256)
    (rough : B ≤ scale-expandQuarter mainTable false (2*(14432-4*h)+16))
    (top : topLaneAt (2*(14432-4*h)+16) (expandQuarter mainTable) ≤ T)
    (refund : credit ≤ stripWord (expandQuarter pairTable) (2*(14432-4*h)+16) (4*(h+1)) count)
    (positive : (0:ℤ) < ((B*initial (4*(h+1))/scale:ℕ):ℤ) -
      ((spatialDebit h+8439821820698+T:ℕ):ℤ)-1+credit) : HoldsAt n := by
  let s := 2*(14432-4*h)+16
  let j := 4*(h+1)
  have base : 96 ≤ h := by rcases band with rfl|rfl <;> decide
  have room : s+4*Y < DyadicBandNoPairs.width := by rcases band with rfl|rfl <;> decide
  have master : 4*h ≤ 14432 := by rcases band with rfl|rfl <;> decide
  have start : s ≤ 168 := by rcases band with rfl|rfl <;> decide
  have scores : 2*Y ≤ j ∧ j < 3*Y ∧ j ≤ Z+2*Y := by rcases band with rfl|rfl <;> decide
  have square : dyadicSquareDebit (4*h) Z scale = 1 := by
    rcases band with rfl|rfl <;> norm_num [dyadicSquareDebit,Nat.ceilDiv_eq_add_pred_div,scale,Z]
  have large : (2:ℕ)^48 ≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) base
  have enough : 1999 ≤ n := (by decide : 1999 ≤ 2^48).trans large
  have source : 2^(4*h) ≤ ((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have score : 2^(4*h) ≤ (n^2+2*n)^4 := by rwa [←window_x]
  have upper : ((n+1)^2-1)^4 ≤ 2^j := by
    unfold j
    rw [Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  have ratio : FineD9.QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  refine holdsAt_of_score_data_with_refund theta enough room scores square score upper
    (fun A _ => HalfTable.Packed.HighD3QuarterStride.table_sound_at (n:=n) (A:=A) (a:=4*h) large master source)
    rough top positive ?_ (stripPairs count) (fun _ => strip_good) ?_
  · intro A member
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using member
    have markedBand : h=3589 ∨ h=3590 ∨ h=3591 ∨ h=3592 :=
      band.elim Or.inl (fun value => Or.inr (Or.inl value))
    have bill := HighMarkedHarmonicNoPsi.analytic_marks_at TailPrimeInputsRH.rh theta snapshot_checked
      exact_total.le markedBand enough side (show 2^(4*h) ≤ (n^2+2*n)^4 from score)
    exact bill
  · intro A _
    have checked : Bounds s n A DyadicBandNoPairs.width (quarterPrefix 1440) (expandQuarter pairTable) :=
      refund_table_sound (n:=n) (A:=A) (a:=4*h) large master source
    have paid := strip_sound (j:=j) (count:=count) theta ratio (show 2≤n by omega)
      start fits (by have := scores.1; omega) checked
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast refund) (by norm_num : (0:ℝ) ≤ Y)) (HalfTable.halfTableVolume_nonneg n Z)).trans paid

theorem refund_margin3590 :
    (((scale-rough3590Digit)*initial 14364/scale:ℕ):ℤ) -
    ((spatialDebit 3590+8439821820698+topFrom4 top3590Tail:ℕ):ℤ)-1+
    (stripWordOfTail credit3590Tail 160 14364 96:ℤ) = 1251259926 := by decide +kernel

theorem refund_margin3589 :
    (((scale-rough3589Digit)*initial 14360/scale:ℕ):ℤ) -
    ((spatialDebit 3589+8439821820698+topFrom4 top3589Tail:ℕ):ℤ)-1+
    (stripWordOfTail credit3589Tail 168 14360 96:ℤ) = 2667631180 := by decide +kernel

theorem refund_verified3590 {n : ℕ} (lo : 2^3590 ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^3591) :
    HoldsAt n := by
  exact verify_lower (h:=3590) (count:=96) (Or.inr rfl) lo hi (by decide) rough3590_read.ge top3590_read.le
    (credit3590_read 96).ge (refund_margin3590 ▸ (by decide : (0:ℤ)<1251259926))

theorem refund_verified3589 {n : ℕ} (lo : 2^3589 ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^3590) :
    HoldsAt n := by
  exact verify_lower (h:=3589) (count:=96) (Or.inl rfl) lo hi (by decide) rough3589_read.ge top3589_read.le
    (credit3589_read 96).ge (refund_margin3589 ▸ (by decide : (0:ℤ)<2667631180))

#print axioms refund_verified3590
#print axioms refund_verified3589

end OppermannP2.HighD9NoPsi
