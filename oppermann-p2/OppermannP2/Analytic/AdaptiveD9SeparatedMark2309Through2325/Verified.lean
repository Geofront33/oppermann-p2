import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.MarkerChord
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.PhysicalGross
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.PhysicalTail
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.Transfer
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.RefundVerified
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.AffineRefund

namespace OppermannP2.AdaptiveD9SeparatedMark2309Through2325

open Finset HalfTable AdaptiveD9CompactPhysical
open SievePointwise (dyadicSquareDebit)
open AdaptiveD9BandAxes (phase)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

abbrev globalIndex (k : Fin 16) : Fin 32 :=
  AdaptiveD9BandAxes.translate 16 (by decide) k

private theorem height_eq (k : Fin 16) : AdaptiveD9CompactBand2293Through2325.localHeight (globalIndex k)=localHeight k := by
  unfold AdaptiveD9CompactBand2293Through2325.localHeight localHeight
  simp only [globalIndex,AdaptiveD9BandAxes.translate]
  omega

private theorem trim_eq (k : Fin 16) : AdaptiveD9CompactBand2293Through2325.trim (globalIndex k)=trim k := by
  unfold AdaptiveD9CompactBand2293Through2325.trim trim
  simp only [globalIndex,AdaptiveD9BandAxes.translate]
  omega

private theorem width_eq (k : Fin 16) : AdaptiveD9CompactBand2293Through2325.K (globalIndex k)=K k := by
  unfold AdaptiveD9CompactBand2293Through2325.K K
  rw [height_eq k]

private theorem tables_eq (k : Fin 16) : AdaptiveD9CompactBand2293Through2325.tables (globalIndex k)=tables k := by
  funext v
  unfold AdaptiveD9CompactBand2293Through2325.tables tables
  rw [height_eq k]

private theorem credit_eq (k : Fin 16) : AdaptiveD9CompactBand2293Through2325.credit (globalIndex k)=credit k := by
  unfold AdaptiveD9CompactBand2293Through2325.credit credit
  rw [height_eq k,trim_eq k,width_eq k,tables_eq k]

private theorem mark_split (power : ℤ→ℕ) (k : Fin 16) :
    (∑ i∈Icc 59 ((trim k-1)/4), min (markedFor power k i) (FineD9.markedBitWords (tables k 239) 0 239 (trim k) i)) ≤
      analyticMarkedFor power k+∑ i∈Icc 263 ((trim k-1)/4), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i := by
  have fit := k.isLt
  have lo : 262 ≤ (trim k-1)/4 := by unfold trim; omega
  have part : Icc 59 ((trim k-1)/4)=Icc 59 262 ∪ Icc 263 ((trim k-1)/4) := by
    ext i
    simp only [mem_union,mem_Icc]
    omega
  have sep : Disjoint (Icc 59 262) (Icc 263 ((trim k-1)/4)) := by
    apply disjoint_left.mpr
    intro i h₁ h₂
    have a := (mem_Icc.mp h₁).2
    have b := (mem_Icc.mp h₂).1
    omega
  rw [part,sum_union sep,analyticMarkedFor]
  exact add_le_add (sum_le_sum (fun _ _ => min_le_left ..)) (sum_le_sum (fun _ _ => min_le_right ..))

private theorem square_eq : ∀ k : Fin 16, dyadicSquareDebit (localHeight k) 239 scale=1 := by decide +kernel

theorem margin_floor (k : Fin 16) :
    (3209885879:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+
      AdaptiveD9CompactBand2293Through2325.physicalPairAffineLower (globalIndex k)-(trim k:ℝ)*1-
      localMarkChord k+AdaptiveD9CompactBand2293Through2325.commonRefundChord (globalIndex k) := by
  have first_eq (q : Fin 32) : q=AdaptiveD9CompactBand2293Through2325.firstPhysicalHeight (phase q) ↔ q.val<2 := by
    have position : (AdaptiveD9CompactBand2293Through2325.firstPhysicalHeight (phase q)).val=q.val%2 := rfl
    rw [Fin.ext_iff,position]
    omega
  simp only [AdaptiveD9CompactBand2293Through2325.physicalPairAffineLower,first_eq]
  fin_cases k <;> norm_num [physicalGrossLower,growingGrossLower,endpointGrossReceipts,physicalMarkUpper,
    physicalMarkEnvelope,localMarkChord,markLeft,markRight,firstMarked,lastMarked,
    AdaptiveD9CompactBand2293Through2325.affineRefundReceipt,
    AdaptiveD9CompactBand2293Through2325.commonRefundChord,AdaptiveD9CompactBand2293Through2325.firstRefund,AdaptiveD9CompactBand2293Through2325.lastRefund,
    AdaptiveD9CompactBand2293Through2325.firstPhysicalHeight,AdaptiveD9CompactBand2293Through2325.trim,AdaptiveD9CompactBand2293Through2325.localHeight,
    AdaptiveD9BandAxes.bandChord,AdaptiveD9BandAxes.chord,AdaptiveD9BandAxes.phase,AdaptiveD9BandAxes.ordinal,
    AdaptiveD9BandAxes.axisLength,AdaptiveD9BandAxes.translate,AdaptiveD9BandAxes.first,AdaptiveD9BandAxes.last,
    AdaptiveD9BandAxes.lift,globalIndex,liftParity,terminalOrdinal,
    firstPhysicalHeight,lastPhysicalHeight,firstMarkPrice,lastMarkPrice,localHeight,trim]

theorem verified {n : ℕ} (lo : 2^2309 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2325) : HoldsAt n := by
  refine of_margin_with packedPower packedPower_certified (fun k => ?_) lo hi
  have gross := physical_gross k
  have physicalMark := physical_mark_tail k
  have physicalPair := AdaptiveD9CompactBand2293Through2325.physicalPairAffineLower_sound (globalIndex k)
  rw [height_eq k,trim_eq k,width_eq k,tables_eq k] at physicalPair
  have analysis := AdaptiveD9CompactBand2293Through2325.commonRefund_verified (globalIndex k)
  rw [trim_eq k] at analysis
  have yp : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  have marks := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mark_split packedPower k) : (_:ℝ) ≤ _) yp.le
  have refunds_nat := AdaptiveD9CompactBand2293Through2325.partitioned_credit_le (globalIndex k)
  rw [height_eq k,trim_eq k,width_eq k,tables_eq k,credit_eq k] at refunds_nat
  have refunds := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr refunds_nat : (_:ℝ) ≤ _) yp.le
  have charged := localMarkChord_sound k
  have margin := margin_floor k
  have room : 0<(3153925495:ℝ)*trim k := mul_pos (by norm_num) yp
  have positive : (0:ℝ) < (trim k:ℝ)*(marginFor packedPower k:ℝ) := by
    unfold marginFor
    rw [square_eq k]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_add,mul_add,mul_sub,Nat.cast_ofNat] at marks refunds ⊢
    rw [Nat.cast_sum] at refunds
    linarith only [gross,physicalMark,physicalPair,analysis,marks,refunds,charged,margin,room]
  exact_mod_cast (mul_pos_iff_of_pos_left yp).mp positive

#print axioms margin_floor
#print axioms verified

end
end OppermannP2.AdaptiveD9SeparatedMark2309Through2325
