import OppermannP2.Analytic.HighD9NoPsi
import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighReadout

/-! Certified D3 outputs at the addresses read by the pilot height. -/

namespace OppermannP2.HighD9NoPsi

open Finset LegendreP2 DyadicBandNoPairs
open HalfTable (scale Bounds quarterPrefix roundProduct)
open HalfTable.Packed (Rows read lane expandQuarter)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.HighD3QuarterStride (output table_sound)
open LegendreP2.FiniteSieve.SimdWords (digit drop digit_drop)
open private HighD9NoPsi.large_of_height from OppermannP2.Analytic.HighD9NoPsi

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16000

private def topTerm4 (tail q : ℕ) : ℕ :=
  roundProduct
    (FinePrimeMass.weightedUpper scale (4*q) (4*(q+1)) (4*Y))
    (scale+digit tail (q+1-split))

def topFrom4 (tail : ℕ) : ℕ :=
  ((List.range' split (Y-split)).map (topTerm4 tail)).sum

theorem top_eq_from4 {w : Rows} {s shift tail : ℕ} (alignment : s=4*shift)
    (ht : drop (lane w true) (shift+split) = tail) :
    topLaneAt s (expandQuarter w) = topFrom4 tail := by
  unfold topLaneAt topFrom4
  rw [← List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1,
    show split+(Y-split)=Y by decide,←ht]
  apply sum_congr rfl
  intro q hq
  have qLo := (mem_Ico.mp hq).1
  have address : (s+4*(q+1)+3)/4=shift+split+(q+1-split) := by
    omega
  simp only [FineD9.markedRangeWord,topTerm4,expandQuarter,HalfTable.Packed.read,digit_drop,address]

private def lowerDigit4 : ℕ := packedLowerDigit% output, 38
private def upperTail4 : ℕ := packedUpperTail% output, 7018

theorem rough_stride : scale-expandQuarter output false offset = roughBound := by
  have digitEq : expandQuarter output false offset=lowerDigit4 := rfl
  rw [digitEq]
  decide +kernel

theorem top_stride : topLaneAt offset (expandQuarter output) = topBound := by
  have tailEq : drop (lane output true) (38+split)=upperTail4 := rfl
  rw [top_eq_from4 (by decide : offset=4*38) tailEq]
  decide +kernel

theorem physical_stride {n A : ℕ} (lo : 2^3592 ≤ (n+1)^2-1) :
    Bounds offset n A DyadicBandNoPairs.width (quarterPrefix Z) (expandQuarter output) := by
  have score := (quarter_score_le_iff ((n+1)^2-1) 3592).mpr lo
  have before : 2^14364 ≤ ((n+1)^2-1)^4 := (by decide : 2^14364 ≤ (2:ℕ)^14368).trans score
  exact table_sound (HighD9NoPsi.large_of_height lo) before

#print axioms rough_stride
#print axioms top_stride
#print axioms physical_stride

end OppermannP2.HighD9NoPsi
