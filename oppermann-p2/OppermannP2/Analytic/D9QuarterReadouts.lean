import OppermannP2.Analytic.D9UnitPairRefund
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.HalfTableAddressMonotone

/-! Rough and marked-cofactor readouts at individual quarter scores. -/

namespace OppermannP2.D9Terminal.QuarterReadouts

open Finset LegendreP2 FineD9
open HalfTable (scale roundProduct AddressMonotone)
open HalfTable.Packed (Rows expandQuarter lane)
open LegendreP2.FiniteSieve.SimdWords (digit digit_drop drop)

def roughRead (tail start h : ℕ) : ℕ :=
  scale-digit tail ((scoreOffset h+3)/4-start)

theorem rough_eq {words : Rows} {tail start h : ℕ} (known : drop (lane words false) start=tail)
    (live : start≤(scoreOffset h+3)/4) :
    scale-expandQuarter words false (scoreOffset h)=roughRead tail start h := by
  simp only [roughRead,←known,digit_drop,Nat.add_sub_of_le live,expandQuarter,HalfTable.Packed.read]

def topQuarter (tail start h Y q : ℕ) : ℕ :=
  roundProduct (FinePrimeMass.weightedUpper scale (4*q) (4*(q+1)) (4*Y))
    (scale+digit tail ((scoreOffset h+4*(q+1)+3)/4-start))

def topRead (tail start h Y split : ℕ) : ℕ :=
  ∑ q∈Ico (4*split) Y,topQuarter tail start h Y q

theorem top_le {words : Rows} {tail start h z Y split : ℕ} (known : drop (lane words true) start=tail)
    (live : start≤(scoreOffset h+4*(4*split+1)+3)/4) (zSplit : z≤4*split) :
    (∑ i∈Ico split ((Y-1)/4+1),markedBitWords (expandQuarter words) (scoreOffset h) z Y i) ≤
      topRead tail start h Y split := by
  have cell (i : ℕ) (hi : i∈Ico split ((Y-1)/4+1)) :
      markedBitWords (expandQuarter words) (scoreOffset h) z Y i ≤
      ∑ q∈Ico (max z (4*i)) (min Y (4*(i+1))),topQuarter tail start h Y q := by
    unfold markedBitWords
    apply sum_le_sum
    intro q hq
    have qMin : 4*split≤q := by
      have ib := (mem_Ico.mp hi).1
      have qb := (mem_Ico.mp hq).1.trans' (le_max_right z (4*i))
      omega
    have address : start≤(scoreOffset h+4*(q+1)+3)/4 := by omega
    have compare : markedRangeWord (expandQuarter words) (scoreOffset h) (4*q) (4*(q+1)) Y =
        topQuarter tail start h Y q := by
      simp only [markedRangeWord,topQuarter,←known,digit_drop,Nat.add_sub_of_le address,
        expandQuarter,HalfTable.Packed.read]
    rw [←compare]
    exact min_le_left _ _
  refine (sum_le_sum cell).trans_eq ?_
  unfold topRead
  have mapTo : ∀ q∈Ico (4*split) Y, q/4∈Ico split ((Y-1)/4+1) := by
    intro q hq
    obtain ⟨lo,hi⟩ := mem_Ico.mp hq
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  rw [←sum_fiberwise_of_maps_to mapTo]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext q
  have lower := (mem_Ico.mp hi).1
  simp only [mem_filter,mem_Ico,max_le_iff,lt_min_iff]
  omega

theorem scoreOffset_antitone : Antitone scoreOffset := by
  intro a b lo
  unfold scoreOffset
  omega

theorem topRead_le_at_left {capacity : ℕ} {words : Rows} {tail start first h Y split : ℕ}
    (ordered : AddressMonotone capacity (expandQuarter words))
    (known : drop (lane words true) start=tail) (later : first ≤ h)
    (fits : scoreOffset first+4*Y < capacity) (available : start≤(scoreOffset h+4*(4*split+1)+3)/4) :
    topRead tail start h Y split ≤ topRead tail start first Y split := by
  unfold topRead
  apply sum_le_sum
  intro q hq
  have q_bounds := mem_Ico.mp hq
  have offset_order := scoreOffset_antitone later
  have now : start≤(scoreOffset h+4*(q+1)+3)/4 := by omega
  have old : start≤(scoreOffset first+4*(q+1)+3)/4 := by omega
  have later_address : scoreOffset h+4*(q+1) ≤ scoreOffset first+4*(q+1) := Nat.add_le_add_right offset_order _
  have last_address : scoreOffset first+4*(q+1)<capacity := by omega
  have word := ordered true _ _ later_address last_address
  simp only [topQuarter,←known,digit_drop,Nat.add_sub_of_le now,Nat.add_sub_of_le old]
  unfold roundProduct LegendreP2.Elementary.up
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left word _)

theorem of_quarter_height_cells {n first last : ℕ}
    (cells : ∀ h, first≤h → h<last → 2^h≤((n+1)^2-1)^4 → ((n+1)^2-1)^4<2^(h+1) → HoldsAt n)
    (lo : 2^first≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^last) : HoldsAt n := by
  let X := ((n+1)^2-1)^4
  let h := X.log2
  have xpos : 0<X := (Nat.two_pow_pos first).trans_le lo
  have base : 2^h≤X := Nat.log2_self_le xpos.ne'
  have cap : X<2^(h+1) := @Nat.lt_log2_self X
  have lower : first≤h := by
    by_contra! short
    exact (lo.trans_lt (cap.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).false
  have upper : h<last := by
    by_contra! long
    exact ((Nat.pow_le_pow_right (by decide) long).trans_lt (base.trans_lt hi)).false
  exact cells h lower upper base cap

#print axioms top_le
#print axioms topRead_le_at_left
#print axioms of_quarter_height_cells

end OppermannP2.D9Terminal.QuarterReadouts
