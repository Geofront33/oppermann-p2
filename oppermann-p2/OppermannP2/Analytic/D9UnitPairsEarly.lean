import OppermannP2.Analytic.D9UnitPairs282
import OppermannP2.HalfTableHighD3Stages.D9UnitBankEarly

/-! Shared unit-score cofactor refunds for the lower sieve cutoffs. -/

namespace OppermannP2.D9Terminal.UnitPairsEarly

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.D9UnitBankEarly (bank bank_sound read_correct)
open DyadicPrimeMass (boundary)
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9

set_option Elab.async false

def rowCredit (z a J Y cols i : ℕ) : ℕ :=
  unitRowCredit HalfTable.Packed.D9UnitBankEarly.read a z J Y cols i

theorem rowCredit_mono (z a J Y i : ℕ) {small large : ℕ} (order : small ≤ large) :
    rowCredit z a J Y small i ≤ rowCredit z a J Y large i := by
  unfold rowCredit unitRowCredit
  simp only [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact sum_le_sum_of_subset (range_subset_range.mpr order)

theorem prefix_credit_le (z a J Y rows cols : ℕ) (selected : ℕ → ℕ) :
    (∑ i∈Ico 0 rows,rowCredit z a J Y (min cols (selected i)) i) ≤
      ∑ i∈range rows,rowCredit z a J Y cols i := by
  rw [Nat.Ico_zero_eq_range]
  exact sum_le_sum (fun i _ => rowCredit_mono z a J Y i (min_le_left _ _))

theorem credit_eq {z a J Y rows cols : ℕ} (low : 232≤z) (last : a≤2604) (fit : z+rows≤384) :
    unitCredit (fun q => expandQuarter (bank q)) a z J Y rows cols =
      ∑ i∈range rows,rowCredit z a J Y cols i := by
  have replace : unitCredit (fun q => expandQuarter (bank q)) a z J Y rows cols =
      unitCredit HalfTable.Packed.D9UnitBankEarly.read a z J Y rows cols := by
    apply unitCredit_congr
    intro i hi j _ _
    dsimp only
    symm
    apply read_correct
    · rw [unitBox_end]; omega
    · rw [unitBox_end]; omega
    · unfold QuarterRectangle.address unitBox scoreOffset
      dsimp only
      omega
  rw [replace,unitCredit_by_rows]
  rfl

theorem refund_from_read {n A z a J₀ J Y rows cols F : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^a≤((n+1)^2-1)^4) (low : 232≤z) (last : a≤2604) (fit : z+rows≤384)
    (yp : 0<Y) (yh : Y≤J₀) (higher : J₀≤J)
    (quote : F ≤ ∑ i∈range rows,rowCredit z a J₀ Y cols i) :
    (F:ℝ)*Y*halfTableVolume n z ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary z),halfTent n A m*refund (J:ℝ) Y m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio :=
    SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have bound := unitCredit_sound (a:=a) (z:=z) (J₀:=J₀) (J:=J) (Y:=Y)
    (rows:=rows) (cols:=cols) theta ratio small hA (by omega) yp yh higher
    (fun q => expandQuarter (bank q)) (fun i hi => bank_sound (by omega) (by omega) hn (by omega) height)
  rw [credit_eq low last fit] at bound
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr quote) (Nat.cast_nonneg Y)) (HalfTable.halfTableVolume_nonneg n z)).trans bound

#print axioms refund_from_read

end OppermannP2.D9Terminal.UnitPairsEarly
