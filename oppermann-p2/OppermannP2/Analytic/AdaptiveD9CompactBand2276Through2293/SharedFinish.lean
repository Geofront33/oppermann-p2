import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.Transfer
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.PhysicalGross
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.PhysicalTail
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.MarkerChord
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.RefundEndpoints
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.AffineRefund

/-! Local marking with the global two-parity D8 refund of scores 2260–2292. -/

namespace OppermannP2.AdaptiveD9CompactBand2276Through2293

open Finset HalfTable AdaptiveD9CompactPhysical
open SievePointwise (dyadicSquareDebit)
open AdaptiveD9BandAxes (phase)
open BrunBudget (PowerWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

def globalIndex (k : Fin 17) : Fin 33 := ⟨16+k.val, by have fit := k.isLt; omega⟩

private theorem height_global (k : Fin 17) : AdaptiveD9CompactBand2260Through2293.localHeight (globalIndex k)=localHeight k := by
  simp [AdaptiveD9CompactBand2260Through2293.localHeight,globalIndex,localHeight] <;> omega

private theorem trim_global (k : Fin 17) : AdaptiveD9CompactBand2260Through2293.trim (globalIndex k)=trim k := by
  simp [AdaptiveD9CompactBand2260Through2293.trim,globalIndex,trim] <;> omega

private theorem K_global (k : Fin 17) : AdaptiveD9CompactBand2260Through2293.K (globalIndex k)=K k := by
  simp only [K,AdaptiveD9CompactBand2260Through2293.K,height_global]

private theorem tables_global (k : Fin 17) : AdaptiveD9CompactBand2260Through2293.tables (globalIndex k)=tables k := by
  funext v
  simp only [tables,AdaptiveD9CompactBand2260Through2293.tables,height_global]

private theorem credit_global (k : Fin 17) : AdaptiveD9CompactBand2260Through2293.credit (globalIndex k)=credit k := by
  simp only [AdaptiveD9CompactBand2260Through2293.credit,credit,K_global,tables_global,height_global,trim_global]

private theorem mark_split (power : ℤ→ℕ) (k : Fin 17) :
    (∑ i∈Icc 58 ((trim k-1)/4), min (markedFor power k i) (FineD9.markedBitWords (tables k 233) 0 233 (trim k) i)) ≤
      analyticMarkedFor power k+∑ i∈Icc 256 ((trim k-1)/4), FineD9.markedBitWords (tables k 233) 0 233 (trim k) i := by
  have fit := k.isLt
  have lo : 255 ≤ (trim k-1)/4 := by unfold trim; omega
  have part : Icc 58 ((trim k-1)/4)=Icc 58 255 ∪ Icc 256 ((trim k-1)/4) := by
    ext i
    simp only [mem_union,mem_Icc]
    omega
  have sep : Disjoint (Icc 58 255) (Icc 256 ((trim k-1)/4)) := by
    apply disjoint_left.mpr
    intro i h₁ h₂
    have a := (mem_Icc.mp h₁).2
    have b := (mem_Icc.mp h₂).1
    omega
  rw [part,sum_union sep,analyticMarkedFor]
  exact add_le_add (sum_le_sum (fun _ _ => min_le_left ..)) (sum_le_sum (fun _ _ => min_le_right ..))

private theorem square_eq : ∀ k : Fin 17, dyadicSquareDebit (localHeight k) 233 scale=1 := by decide +kernel


private theorem shared_margin_floor (k : Fin 17) :
    (1190000000:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+
      AdaptiveD9CompactBand2260Through2293.physicalPairAffineLower (globalIndex k) -(trim k:ℝ)*1-localMarkChord k+
      AdaptiveD9CompactBand2260Through2293.commonRefundChord (globalIndex k) := by
  fin_cases k <;> simp [physicalGrossLower,growingGrossLower,endpointGrossReceipts,physicalMarkUpper,
    physicalMarkEnvelope,AdaptiveD9CompactBand2260Through2293.physicalPairAffineLower,AdaptiveD9CompactBand2260Through2293.affineRefundReceipt,AdaptiveD9CompactBand2260Through2293.firstPhysicalHeight,
    localMarkChord,AdaptiveD9CompactBand2260Through2293.commonRefundChord,AdaptiveD9BandAxes.bandChord,AdaptiveD9BandAxes.chord,
    AdaptiveD9BandAxes.phase,AdaptiveD9BandAxes.ordinal,AdaptiveD9BandAxes.last,AdaptiveD9BandAxes.axisLength,
    firstPhysicalHeight,lastPhysicalHeight,AdaptiveD9BandAxes.lift,AdaptiveD9BandAxes.first,
    firstMarkPrice,lastMarkPrice,localHeight,trim,globalIndex,AdaptiveD9CompactBand2260Through2293.localHeight,AdaptiveD9CompactBand2260Through2293.trim,
    markLeft,markRight,firstMarked,lastMarked,liftParity,terminalOrdinal,AdaptiveD9CompactBand2260Through2293.firstRefund,AdaptiveD9CompactBand2260Through2293.lastRefund,
    Fin.ext_iff] <;> norm_num

theorem verified {n : ℕ} (lo : 2^2276 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2293) : HoldsAt n := by
  refine of_margin_with packedPower packedPower_certified (fun k => ?_) lo hi
  have gross := physical_gross k
  have physical_mark := physical_mark_tail k
  have physical_pair := AdaptiveD9CompactBand2260Through2293.physicalPairAffineLower_sound (globalIndex k)
  have yp : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  have marks := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mark_split packedPower k) : (_:ℝ) ≤ _) yp.le
  have refunded := AdaptiveD9CompactBand2260Through2293.partitioned_credit_le (globalIndex k)
  rw [credit_global] at refunded
  have refunds := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr refunded : (_:ℝ) ≤ _) yp.le
  have analytic_marks := localMarkChord_sound k
  have analytic_refund := AdaptiveD9CompactBand2260Through2293.checked_commonRefundChord (globalIndex k)
  have floor := shared_margin_floor k
  have clear : (0:ℝ) < (trim k:ℝ)*(marginFor packedPower k:ℝ) := by
    unfold marginFor
    rw [square_eq k]
    simp only [trim_global] at physical_pair analytic_refund refunds
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,mul_add,mul_sub] at marks refunds ⊢
    rw [Nat.cast_sum] at refunds
    linarith only [gross,physical_mark,physical_pair,marks,refunds,analytic_marks,analytic_refund,floor,yp]
  have realPos : (0:ℝ)<(marginFor packedPower k:ℝ) := (mul_pos_iff_of_pos_left yp).mp clear
  exact_mod_cast realPos

#print axioms shared_margin_floor
#print axioms verified

end
end OppermannP2.AdaptiveD9CompactBand2276Through2293
