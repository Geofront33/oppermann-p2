import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.Transfer
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.PhysicalGross
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.PhysicalTail
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.PhysicalPair
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.PairIndex
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.AffineRefund
import OppermannP2.Analytic.AdaptiveD9ExactPower

/-! The fourteen-height certificate with the fixed analytic endpoint condition.
The physical ledger and the final numerical margin are checked separately. -/

namespace OppermannP2.AdaptiveD9CompactBand2168Through2183

open Finset HalfTable AdaptiveD9CompactPhysical
open SievePointwise (dyadicSquareDebit)
open AdaptiveD9BandAxes (phase)
open private affineRefundReceipt from OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.AffineRefund
open BrunBudget (PowerWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 15) : ℕ := ∑ i∈Icc 52 241, markedFor power k i


abbrev analyticCredit := partitionedAnalyticCredit
abbrev analyticChord := paidAnalyticChord

private theorem mark_split (power : ℤ→ℕ) (k : Fin 15) :
    (∑ i∈Icc 52 ((trim k-1)/4), min (markedFor power k i) (FineD9.markedBitWords (tables k 211) 0 211 (trim k) i)) ≤
      analyticMarkedFor power k+∑ i∈Icc 242 ((trim k-1)/4), FineD9.markedBitWords (tables k 211) 0 211 (trim k) i := by
  have fit := k.isLt
  have lo : 241 ≤ (trim k-1)/4 := by unfold trim; omega
  have part : Icc 52 ((trim k-1)/4)=Icc 52 241 ∪ Icc 242 ((trim k-1)/4) := by
    ext i
    simp only [mem_union,mem_Icc]
    omega
  have sep : Disjoint (Icc 52 241) (Icc 242 ((trim k-1)/4)) := by
    apply disjoint_left.mpr
    intro i h₁ h₂
    have a := (mem_Icc.mp h₁).2
    have b := (mem_Icc.mp h₂).1
    omega
  rw [part,sum_union sep,analyticMarkedFor]
  exact add_le_add (sum_le_sum (fun _ _ => min_le_left ..)) (sum_le_sum (fun _ _ => min_le_right ..))

private theorem square_eq : ∀ k : Fin 15, dyadicSquareDebit (localHeight k) 211 scale=1 := by decide +kernel

theorem endpoint_margin_floor (k : Fin 15) :
    (3661692198:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+physicalPairLower k-(trim k:ℝ)*1-analyticChord k := by
  have refund := physicalPairAffineLower_le k
  suffices h : (3661692198:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+
      physicalPairAffineLower k-(trim k:ℝ)*1-analyticChord k by linarith
  fin_cases k <;> norm_num [physicalGrossLower,growingGrossLower,endpointGrossReceipts,physicalMarkUpper,
    physicalMarkEnvelope,physicalPairAffineLower,affineRefundReceipt,analyticChord,paidAnalyticChord,AdaptiveD9BandAxes.bandChord,
    AdaptiveD9BandAxes.chord,AdaptiveD9BandAxes.phase,AdaptiveD9BandAxes.ordinal,AdaptiveD9BandAxes.last,
    AdaptiveD9BandAxes.axisLength,firstSignedCost,lastSignedCost,firstPhysicalHeight,lastPhysicalHeight,
    AdaptiveD9BandAxes.lift,AdaptiveD9BandAxes.first,firstMarkPrice,lastMarkPrice,localHeight,trim]

theorem endpoint_margin_positive (k : Fin 15) :
    0 < physicalGrossLower k-physicalMarkUpper k+physicalPairLower k-(trim k:ℝ)*1-analyticChord k := by
  have y : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  exact (mul_pos (by norm_num) y).trans_le (endpoint_margin_floor k)

/-- All physical ingredients and the strict numerical inequality are checked.
Only the bound from the analytic pricing functions to the parity chords is
left as an explicit hypothesis. -/
theorem of_analytic_chord_with_slack (power : ℤ→ℕ) (certified : ∀ m, PowerWord m 32 (power m))
    (slack : ℕ) (fit : slack ≤ 3661692197)
    (analytic : ∀ k : Fin 15, (trim k:ℝ)*((analyticMarkedFor power k:ℝ)-analyticCredit k) ≤
      analyticChord k+(slack:ℝ)*trim k)
    {n : ℕ} (lo : 2^2168 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2183) : HoldsAt n := by
  refine of_margin_with power certified (fun k => ?_) lo hi
  have gross := physical_gross k
  have physical_mark := physical_mark_tail k
  have physical_pair := physical_pair_sum k
  have yp : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  have marks := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mark_split power k) : (_:ℝ) ≤ _) yp.le
  have refunds := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (partitioned_credit_le k) : (_:ℝ) ≤ _) yp.le
  have research := analytic k
  have floor := endpoint_margin_floor k
  have enough : (slack:ℝ) ≤ 3661692197 := by exact_mod_cast fit
  have room := mul_le_mul_of_nonneg_right enough yp.le
  have goal : (0:ℝ) < (trim k:ℝ)*(marginFor power k:ℝ) := by
    unfold marginFor
    rw [square_eq k]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_add,mul_add,mul_sub,Nat.cast_ofNat] at marks refunds research ⊢
    rw [Nat.cast_sum] at refunds
    linarith only [gross,physical_mark,physical_pair,marks,refunds,research,floor,room,yp]
  have realPos : (0:ℝ)<(marginFor power k:ℝ) := (mul_pos_iff_of_pos_left yp).mp goal
  exact_mod_cast realPos

#print axioms endpoint_margin_floor
#print axioms of_analytic_chord_with_slack

end
end OppermannP2.AdaptiveD9CompactBand2168Through2183
