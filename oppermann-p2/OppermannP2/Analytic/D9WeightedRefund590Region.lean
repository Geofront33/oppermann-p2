import OppermannP2.Analytic.D9TerminalMixedRefund
import OppermannP2.Analytic.D9WeightedPairs590Analytic
import OppermannP2.Analytic.AdaptiveD9RefundByBox

/-! Keep the certified H590 analytic refund on its original prime-pair region. -/

namespace OppermannP2.D9Terminal.H590Analytic

open Finset LegendreP2 FineD9
open SievePointwise (score)
open AdaptiveD9VariableReadouts (pairBox)
open AdaptivePairRepriced (Choice)
open HalfTable (halfTableVolume scale)
open DyadicPrimeMass (boundary)
open private score_boundary from OppermannP2.Analytic.AdaptiveD9RefundByBox
open private window_x from OppermannP2.DyadicBandNoPairs
open private choices keyList keys credit paid shapeValid validMember soundChoice from
  OppermannP2.Analytic.D9WeightedPairs590Analytic

set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

noncomputable def lowPairs : Finset (ℕ×ℕ) := pairRegion 256 2361 1153 keys

private theorem lowPairs_eq : lowPairs = pairRegion 256 2361 1153 keys := rfl

attribute [local irreducible] lowPairs ledgerPairs

theorem lowPairGood {r : ℕ×ℕ} (hr : r∈lowPairs) : RefundPair 256 r :=
  pairRegion_good (lowPairs_eq ▸ hr)

theorem lowPairBox {r : ℕ×ℕ} (hr : r∈lowPairs) :
    (primePairBit r).1<70 ∧ (primePairBit r).1<(primePairBit r).2 := by
  rw [lowPairs_eq,pairRegion,Finset.filter_congr_decidable] at hr
  have member : primePairBit r∈keys := (mem_filter.mp hr).2
  change primePairBit r∈keyList.toFinset at member
  rw [List.mem_toFinset,keyList] at member
  obtain ⟨c,inside,eq⟩ := List.mem_map.mp member
  rw [←eq]
  change c.p<70 ∧ c.p<c.q
  have checked := validMember c inside
  by_cases low : c.p≤66
  · simp only [shapeValid,low,ite_true] at checked
    exact ⟨by omega,checked.2.2.1⟩
  · simp only [shapeValid,low,ite_false] at checked
    exact ⟨by have fits := checked.2.1; omega,checked.2.2.1⟩

private theorem raw_low {n A : ℕ} (large : 2^48≤n) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2360≤((n+1)^2-1)^4) :
    ((77062170577:ℕ):ℝ)*((1153:ℕ):ℝ)*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ r∈lowPairs,SieveMass.pairRefundMass n A ((2361:ℕ):ℝ) ((1153:ℕ):ℝ) r := by
  have hn := (by decide : 1999≤2^48).trans large
  have scoreBound : 2^2360≤(n^2+2*n)^4 := by rwa [←window_x]
  rw [lowPairs_eq]
  refine pairMass_of_boxes (Z:=256) (J:=2361) (Y:=1153) keys credit (fun b _ => ?_) paid
  unfold credit
  split
  · rename_i c found
    have member := List.mem_of_find?_eq_some found
    have box : pairBox c = b :=
      beq_iff_eq.mp (List.find?_some (p:=fun c => pairBox c == b) found)
    rw [←box,pairBox]
    have sound := soundChoice hn side scoreBound c (validMember c member)
    rw [Finset.filter_congr_decidable (ledgerPairs 256 2361 1153) (fun r => primePairBit r=(c.p,c.q))]
    exact sound
  · simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))

theorem low_growth {n A J Y δ : ℕ} (large : 2^48≤n) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2360≤((n+1)^2-1)^4) (gap : J+1153=2361+Y+δ) :
    ((77062170577*1153*(696+δ)/(Y*696):ℕ):ℝ)*Y*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ r∈lowPairs,SieveMass.pairRefundMass n A J Y r := by
  refine pairMass_growth (J₀:=2361) (Y₀:=1153) (G:=696) (by decide) gap lowPairs ?_
    (raw_low large side height)
  intro r hr
  obtain ⟨_,_,lt,cut⟩ := lowPairGood hr
  have left := score_boundary cut
  have right := score_boundary (cut.trans (Nat.cast_le.mpr lt.le))
  norm_num only [Nat.cast_ofNat] at left right ⊢
  linarith only [left,right]

#print axioms lowPairBox
#print axioms low_growth

end OppermannP2.D9Terminal.H590Analytic
