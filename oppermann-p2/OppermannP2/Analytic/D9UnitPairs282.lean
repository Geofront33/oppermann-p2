import OppermannP2.Analytic.D9UnitPairRefund
import OppermannP2.Analytic.TailPrimeInputsRH
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.HalfTableHighD3Stages.D9UnitBank282

/-! Shared unit-score cofactor readouts for sieve cutoff 282. -/

namespace OppermannP2.D9Terminal.UnitPairs282

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.D9UnitBank282 (bank bank_sound read_correct)
open DyadicPrimeMass (boundary)
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9

set_option Elab.async false

def rowCredit (a J Y cols i : ℕ) : ℕ :=
  unitRowCredit HalfTable.Packed.D9UnitBank282.read a 282 J Y cols i

theorem rowCredit_mono (a J Y i : ℕ) {small large : ℕ} (order : small ≤ large) :
    rowCredit a J Y small i ≤ rowCredit a J Y large i := by
  unfold rowCredit unitRowCredit
  simp only [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact sum_le_sum_of_subset (range_subset_range.mpr order)

theorem prefix_credit_le (a J Y cols : ℕ) (selected : ℕ → ℕ) :
    (∑ i∈Ico 0 102,rowCredit a J Y (min cols (selected i)) i) ≤
      ∑ i∈range 102,rowCredit a J Y cols i := by
  rw [Nat.Ico_zero_eq_range]
  exact sum_le_sum (fun i _ => rowCredit_mono a J Y i (min_le_left _ _))

theorem append_credit (f : ℕ → ℕ) {first mid count x y : ℕ} (low : first ≤ mid)
    (left : (∑ i∈Ico first mid,f i)=x)
    (right : ((List.range' mid count).map f).sum=y) :
    (∑ i∈Ico first (mid+count),f i)=x+y := by
  rw [←sum_Ico_consecutive f low (Nat.le_add_right _ _),left]
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',right]

theorem credit_eq {a J Y cols : ℕ} (last : a≤2968) :
    unitCredit (fun q => expandQuarter (bank q)) a 282 J Y 102 cols =
      ∑ i∈range 102,rowCredit a J Y cols i := by
  have replace : unitCredit (fun q => expandQuarter (bank q)) a 282 J Y 102 cols =
      unitCredit HalfTable.Packed.D9UnitBank282.read a 282 J Y 102 cols := by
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

theorem refund_from_read {n A a J₀ J Y cols F : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^a≤((n+1)^2-1)^4) (last : a≤2968) (yp : 0<Y) (yh : Y≤J₀) (higher : J₀≤J)
    (quote : F ≤ ∑ i∈range 102,rowCredit a J₀ Y cols i) :
    (F:ℝ)*Y*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) Y m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio :=
    SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have bound := unitCredit_sound (a:=a) (z:=282) (J₀:=J₀) (J:=J) (Y:=Y)
    (rows:=102) (cols:=cols) theta ratio small hA (by decide) yp yh higher
    (fun q => expandQuarter (bank q)) (fun i hi => bank_sound (by omega) (by omega) hn (by omega) height)
  rw [credit_eq last] at bound
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr quote) (Nat.cast_nonneg Y)) (HalfTable.halfTableVolume_nonneg n 282)).trans bound

#print axioms refund_from_read

end OppermannP2.D9Terminal.UnitPairs282
