import OppermannP2.Analytic.D9TerminalFirstPairs
import OppermannP2.HalfTableHighReadout

/-! Read the rough and high marked-prime terms without replaying the cofactor table. -/

namespace OppermannP2.D9TerminalFirst

open Finset LegendreP2 FineD9
open HalfTable (scale roundProduct)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.HighD3TerminalSeed (output)
open LegendreP2.FiniteSieve.SimdWords (digit digit_drop drop)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1500000

private def lowerWord : ℕ := packedLowerTail% output, 3500
private def upperWord : ℕ := packedUpperTail% output, 7044

def roughWord (h : ℕ) : ℕ := scale-digit lowerWord ((offset h+3)/4-3500)

def topQuarter (h q : ℕ) : ℕ :=
  roundProduct (FinePrimeMass.weightedUpper scale (4*q) (4*(q+1)) (4*3626))
    (scale+digit upperWord ((offset h+4*(q+1)+3)/4-7044))

def topWord (h : ℕ) : ℕ := ∑ q∈Ico 3544 3626, topQuarter h q

theorem rough_eq {h : ℕ} (last : h<1860) :
    scale-expandQuarter output false (offset h) = roughWord h := by
  have main : drop (lane output false) 3500=lowerWord := rfl
  have fits : 3500 ≤ (offset h+3)/4 := by unfold offset; omega
  simp only [roughWord,←main,digit_drop,Nat.add_sub_of_le fits,expandQuarter,HalfTable.Packed.read]

private theorem top_quarter_eq {h q : ℕ} (last : h<1860) (start : 3544 ≤ q) :
    markedRangeWord (expandQuarter output) (offset h) (4*q) (4*(q+1)) 3626 = topQuarter h q := by
  have main : drop (lane output true) 7044=upperWord := rfl
  have fits : 7044 ≤ (offset h+4*(q+1)+3)/4 := by unfold offset; omega
  simp only [markedRangeWord,topQuarter,←main,digit_drop,Nat.add_sub_of_le fits,
    expandQuarter,HalfTable.Packed.read]

theorem top_le {h : ℕ} (last : h<1860) :
    (∑ i∈Icc 886 906, markedBitWords (expandQuarter output) (offset h) 742 3626 i) ≤ topWord h := by
  unfold markedBitWords topWord
  have cell (i : ℕ) (hi : i∈Icc 886 906) :
      (∑ q∈Ico (max 742 (4*i)) (min 3626 (4*(i+1))),
        markedQuarterWord (expandQuarter output) (offset h) 3626 q) ≤
      ∑ q∈Ico (max 742 (4*i)) (min 3626 (4*(i+1))), topQuarter h q := by
    apply sum_le_sum
    intro q hq
    have lo := (mem_Icc.mp hi).1
    have qLo := (mem_Ico.mp hq).1.trans' (le_max_right 742 (4*i))
    rw [←top_quarter_eq last (by omega)]
    exact min_le_left _ _
  refine (sum_le_sum cell).trans_eq ?_
  have mapsto : ∀ q∈Ico 3544 3626, q/4∈Icc 886 906 := by
    intro q hq
    have ⟨lo,hi⟩ := mem_Ico.mp hq
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [←sum_fiberwise_of_maps_to mapsto]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext q
  have lower := (mem_Icc.mp hi).1
  simp only [mem_filter,mem_Ico,max_le_iff,lt_min_iff]
  omega

#print axioms rough_eq
#print axioms top_le

end OppermannP2.D9TerminalFirst
